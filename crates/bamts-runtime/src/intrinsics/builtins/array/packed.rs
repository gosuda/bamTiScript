use std::cmp::Ordering;

use bamts_bytecode::EcmaStringBuilder;
use bamts_native::{Decoded, Value};

use super::value_number;
use crate::{
    ArrayElementKind, EvalFailure, HeapEntry, Host, Machine, PropertyMap, RuntimeErrorKind,
};

/// Chunk size for cooperative fuel and cancellation checks inside packed scans.
pub(super) const PACKED_SCAN_CHUNK: usize = 4096;

pub(super) fn property_map_is_empty(properties: &PropertyMap) -> bool {
    match properties {
        PropertyMap::Shaped { slots, .. } => slots.is_empty(),
        PropertyMap::Dictionary { index, .. } => index.is_empty(),
    }
}

/// Returns `(slot, kind)` when `object` is a runtime `Array` (not a Proxy)
/// holding at least `min_length` packed numeric elements (`Int32` or `Number`).
///
/// Any hole or own indexed descriptor (`Object.defineProperty`, `Object.freeze`,
/// `Object.seal`) stores `Value::HOLE` in `elements`, widening `kind` to `Any`.
pub(super) fn packed_numeric_kind<H: Host>(
    machine: &Machine<'_, H>,
    object: Value,
    min_length: usize,
) -> Option<(usize, ArrayElementKind)> {
    let slot = machine.runtime_slot(object).ok().flatten()?;
    match &machine.heap[slot] {
        HeapEntry::Array { kind, elements, .. }
            if *kind != ArrayElementKind::Any && elements.len() >= min_length =>
        {
            Some((slot, *kind))
        }
        _ => None,
    }
}

pub(super) fn packed_numeric_exact_kind<H: Host>(
    machine: &Machine<'_, H>,
    object: Value,
    exact_length: usize,
) -> Option<(usize, ArrayElementKind)> {
    let slot = machine.runtime_slot(object).ok().flatten()?;
    match &machine.heap[slot] {
        HeapEntry::Array { kind, elements, .. }
            if *kind != ArrayElementKind::Any && elements.len() == exact_length =>
        {
            Some((slot, *kind))
        }
        _ => None,
    }
}

/// Returns `Some(slot)` when `target` is an ordinary extensible, writable
/// `Array` with no explicit own descriptors and backing length `expected_len`.
pub(super) fn plain_writable_target_slot<H: Host>(
    machine: &Machine<'_, H>,
    target: Value,
    expected_len: usize,
) -> Option<usize> {
    let slot = machine.runtime_slot(target).ok().flatten()?;
    match &machine.heap[slot] {
        HeapEntry::Array {
            elements,
            properties,
            extensible,
            length_writable,
            ..
        } if property_map_is_empty(properties)
            && *extensible
            && *length_writable
            && elements.len() == expected_len =>
        {
            Some(slot)
        }
        _ => None,
    }
}

/// Recomputes an `Array`'s `ArrayElementKind` after a whole-array populate or
/// overwrite finishes. Slots backed by `properties` or sparse gaps retain
/// `Value::HOLE` in `elements`, so `for_elements` yields `Any` whenever any
/// hole or explicit indexed descriptor exists.
pub(super) fn recompute_array_element_kind<H: Host>(machine: &mut Machine<'_, H>, array: Value) {
    let Ok(Some(slot)) = machine.runtime_slot(array) else {
        return;
    };
    if let HeapEntry::Array { kind, elements, .. } = &mut machine.heap[slot]
        && *kind != ArrayElementKind::Int32
    {
        *kind = ArrayElementKind::for_elements(elements);
    }
}

pub(super) fn push_int32_ascii(output: &mut EcmaStringBuilder, value: i32) {
    let mut buffer = [0u8; 11];
    let negative = value < 0;
    let mut magnitude = value.unsigned_abs();
    let mut cursor = buffer.len();
    loop {
        cursor -= 1;
        buffer[cursor] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if negative {
        cursor -= 1;
        buffer[cursor] = b'-';
    }
    for &byte in &buffer[cursor..] {
        output.push_unit(u16::from(byte));
    }
}

fn format_int32_stack(value: i32) -> ([u8; 11], u8) {
    let mut buffer = [0u8; 11];
    let negative = value < 0;
    let mut magnitude = value.unsigned_abs();
    let mut cursor = buffer.len();
    loop {
        cursor -= 1;
        buffer[cursor] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if negative {
        cursor -= 1;
        buffer[cursor] = b'-';
    }
    let len = buffer.len() - cursor;
    buffer.copy_within(cursor.., 0);
    (buffer, len as u8)
}

/// Bottom-up stable merge sort over `0..length` that checks cooperative host
/// cancellation before each pass, on every comparison, and before returning.
fn cancellable_stable_sort_indices<H: Host>(
    machine: &Machine<'_, H>,
    length: usize,
    mut compare: impl FnMut(usize, usize) -> Ordering,
) -> Result<Vec<usize>, EvalFailure> {
    let mut indices = Vec::new();
    indices.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    indices.extend(0..length);
    let mut scratch = Vec::new();
    scratch.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    let mut width = 1usize;
    while width < length {
        machine.check_cancel().map_err(EvalFailure::Runtime)?;
        scratch.clear();
        let step = width.saturating_mul(2);
        let mut start = 0usize;
        while start < length {
            let middle = start.saturating_add(width).min(length);
            let end = start.saturating_add(step).min(length);
            let (mut left, mut right) = (start, middle);
            while left < middle && right < end {
                machine.check_cancel().map_err(EvalFailure::Runtime)?;
                if compare(indices[left], indices[right]) == Ordering::Greater {
                    scratch.push(indices[right]);
                    right += 1;
                } else {
                    scratch.push(indices[left]);
                    left += 1;
                }
            }
            scratch.extend_from_slice(&indices[left..middle]);
            scratch.extend_from_slice(&indices[right..end]);
            start = end;
        }
        std::mem::swap(&mut indices, &mut scratch);
        width = step;
    }
    machine.check_cancel().map_err(EvalFailure::Runtime)?;
    Ok(indices)
}

/// Stably sorts the first `length` packed numeric elements of `slot` by
/// ECMAScript default lexicographic (`Number::toString`) code-unit order.
/// Because `Number::toString` emits pure ASCII, UTF-8 byte order equals UTF-16
/// code-unit order while preserving `-0` / `+0` relative order.
pub(super) fn packed_default_sorted_values<H: Host>(
    machine: &Machine<'_, H>,
    slot: usize,
    kind: ArrayElementKind,
    length: usize,
) -> Result<Vec<Value>, EvalFailure> {
    machine.check_cancel().map_err(EvalFailure::Runtime)?;
    if length <= 1 {
        let HeapEntry::Array { elements, .. } = &machine.heap[slot] else {
            unreachable!("packed numeric slot is an array");
        };
        return Ok(elements[..length].to_vec());
    }
    if kind == ArrayElementKind::Int32 {
        let mut keyed = Vec::new();
        keyed.try_reserve_exact(length).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            })
        })?;
        {
            let HeapEntry::Array { elements, .. } = &machine.heap[slot] else {
                unreachable!("packed numeric slot is an array");
            };
            for (idx, &elem) in elements[..length].iter().enumerate() {
                if idx % PACKED_SCAN_CHUNK == 0 {
                    machine.check_cancel().map_err(EvalFailure::Runtime)?;
                }
                let Some(Decoded::Int32(bits)) = elem.decode() else {
                    unreachable!("Int32 element kind holds only Int32 values");
                };
                let (buf, len) = format_int32_stack(bits as i32);
                keyed.push((buf, len, elem));
            }
        }
        let order = cancellable_stable_sort_indices(machine, length, |left_idx, right_idx| {
            let left = &keyed[left_idx];
            let right = &keyed[right_idx];
            left.0[..usize::from(left.1)].cmp(&right.0[..usize::from(right.1)])
        })?;
        let mut sorted = Vec::new();
        sorted.try_reserve_exact(length).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            })
        })?;
        sorted.extend(order.into_iter().map(|idx| keyed[idx].2));
        machine.check_cancel().map_err(EvalFailure::Runtime)?;
        return Ok(sorted);
    }

    let mut keyed = Vec::new();
    keyed.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    {
        let HeapEntry::Array { elements, .. } = &machine.heap[slot] else {
            unreachable!("packed numeric slot is an array");
        };
        for (idx, &elem) in elements[..length].iter().enumerate() {
            if idx % PACKED_SCAN_CHUNK == 0 {
                machine.check_cancel().map_err(EvalFailure::Runtime)?;
            }
            let text = match elem.decode() {
                Some(Decoded::Int32(bits)) => {
                    let (buf, len) = format_int32_stack(bits as i32);
                    String::from_utf8_lossy(&buf[..usize::from(len)]).into_owned()
                }
                Some(Decoded::Number(num)) => crate::format_number(num),
                _ => unreachable!("Number element kind holds only Int32 or Number values"),
            };
            keyed.push((text, elem));
        }
    }
    let order = cancellable_stable_sort_indices(machine, length, |left_idx, right_idx| {
        keyed[left_idx]
            .0
            .as_bytes()
            .cmp(keyed[right_idx].0.as_bytes())
    })?;
    let mut sorted = Vec::new();
    sorted.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    sorted.extend(order.into_iter().map(|idx| keyed[idx].1));
    machine.check_cancel().map_err(EvalFailure::Runtime)?;
    Ok(sorted)
}

pub(super) fn packed_index_of<H: Host>(
    machine: &mut Machine<'_, H>,
    slot: usize,
    kind: ArrayElementKind,
    start: usize,
    length: usize,
    needle: Value,
) -> Result<f64, EvalFailure> {
    let count = length - start;
    if !matches!(
        needle.decode(),
        Some(Decoded::Int32(_) | Decoded::Number(_))
    ) {
        machine
            .consume_fuel(count as u64)
            .map_err(EvalFailure::Runtime)?;
        return Ok(-1.0);
    }
    let target_num = value_number(needle);
    if target_num.is_nan() {
        machine
            .consume_fuel(count as u64)
            .map_err(EvalFailure::Runtime)?;
        return Ok(-1.0);
    }
    if kind == ArrayElementKind::Int32 {
        let as_i32 = target_num as i32;
        if f64::from(as_i32) != target_num {
            machine
                .consume_fuel(count as u64)
                .map_err(EvalFailure::Runtime)?;
            return Ok(-1.0);
        }
        let target_val = Value::int32(as_i32 as u32);
        let mut cursor = start;
        while cursor < length {
            let chunk_end = (cursor + PACKED_SCAN_CHUNK).min(length);
            let found = match &machine.heap[slot] {
                HeapEntry::Array { elements, .. } => elements[cursor..chunk_end]
                    .iter()
                    .position(|&elem| elem == target_val),
                _ => unreachable!("packed numeric slot is an array"),
            };
            if let Some(offset) = found {
                machine
                    .consume_fuel((offset + 1) as u64)
                    .map_err(EvalFailure::Runtime)?;
                return Ok((cursor + offset) as f64);
            }
            machine
                .consume_fuel((chunk_end - cursor) as u64)
                .map_err(EvalFailure::Runtime)?;
            cursor = chunk_end;
        }
        return Ok(-1.0);
    }

    let mut cursor = start;
    while cursor < length {
        let chunk_end = (cursor + PACKED_SCAN_CHUNK).min(length);
        let found = match &machine.heap[slot] {
            HeapEntry::Array { elements, .. } => elements[cursor..chunk_end]
                .iter()
                .position(|&elem| value_number(elem) == target_num),
            _ => unreachable!("packed numeric slot is an array"),
        };
        if let Some(offset) = found {
            machine
                .consume_fuel((offset + 1) as u64)
                .map_err(EvalFailure::Runtime)?;
            return Ok((cursor + offset) as f64);
        }
        machine
            .consume_fuel((chunk_end - cursor) as u64)
            .map_err(EvalFailure::Runtime)?;
        cursor = chunk_end;
    }
    Ok(-1.0)
}

pub(super) fn packed_last_index_of<H: Host>(
    machine: &mut Machine<'_, H>,
    slot: usize,
    kind: ArrayElementKind,
    last: usize,
    needle: Value,
) -> Result<f64, EvalFailure> {
    let total = last + 1;
    if !matches!(
        needle.decode(),
        Some(Decoded::Int32(_) | Decoded::Number(_))
    ) {
        machine
            .consume_fuel(total as u64)
            .map_err(EvalFailure::Runtime)?;
        return Ok(-1.0);
    }
    let target_num = value_number(needle);
    if target_num.is_nan() {
        machine
            .consume_fuel(total as u64)
            .map_err(EvalFailure::Runtime)?;
        return Ok(-1.0);
    }
    if kind == ArrayElementKind::Int32 {
        let as_i32 = target_num as i32;
        if f64::from(as_i32) != target_num {
            machine
                .consume_fuel(total as u64)
                .map_err(EvalFailure::Runtime)?;
            return Ok(-1.0);
        }
        let target_val = Value::int32(as_i32 as u32);
        let mut chunk_end = total;
        while chunk_end > 0 {
            let chunk_start = chunk_end.saturating_sub(PACKED_SCAN_CHUNK);
            let found = match &machine.heap[slot] {
                HeapEntry::Array { elements, .. } => elements[chunk_start..chunk_end]
                    .iter()
                    .rposition(|&elem| elem == target_val),
                _ => unreachable!("packed numeric slot is an array"),
            };
            if let Some(offset) = found {
                let matched = chunk_start + offset;
                machine
                    .consume_fuel((chunk_end - matched) as u64)
                    .map_err(EvalFailure::Runtime)?;
                return Ok(matched as f64);
            }
            machine
                .consume_fuel((chunk_end - chunk_start) as u64)
                .map_err(EvalFailure::Runtime)?;
            chunk_end = chunk_start;
        }
        return Ok(-1.0);
    }

    let mut chunk_end = total;
    while chunk_end > 0 {
        let chunk_start = chunk_end.saturating_sub(PACKED_SCAN_CHUNK);
        let found = match &machine.heap[slot] {
            HeapEntry::Array { elements, .. } => elements[chunk_start..chunk_end]
                .iter()
                .rposition(|&elem| value_number(elem) == target_num),
            _ => unreachable!("packed numeric slot is an array"),
        };
        if let Some(offset) = found {
            let matched = chunk_start + offset;
            machine
                .consume_fuel((chunk_end - matched) as u64)
                .map_err(EvalFailure::Runtime)?;
            return Ok(matched as f64);
        }
        machine
            .consume_fuel((chunk_end - chunk_start) as u64)
            .map_err(EvalFailure::Runtime)?;
        chunk_end = chunk_start;
    }
    Ok(-1.0)
}

pub(super) fn packed_includes<H: Host>(
    machine: &mut Machine<'_, H>,
    slot: usize,
    kind: ArrayElementKind,
    start: usize,
    length: usize,
    needle: Value,
) -> Result<bool, EvalFailure> {
    let count = length - start;
    if !matches!(
        needle.decode(),
        Some(Decoded::Int32(_) | Decoded::Number(_))
    ) {
        machine
            .consume_fuel(count as u64)
            .map_err(EvalFailure::Runtime)?;
        return Ok(false);
    }
    let target_num = value_number(needle);
    if target_num.is_nan() {
        if kind == ArrayElementKind::Int32 {
            machine
                .consume_fuel(count as u64)
                .map_err(EvalFailure::Runtime)?;
            return Ok(false);
        }
        let mut cursor = start;
        while cursor < length {
            let chunk_end = (cursor + PACKED_SCAN_CHUNK).min(length);
            let found = match &machine.heap[slot] {
                HeapEntry::Array { elements, .. } => elements[cursor..chunk_end]
                    .iter()
                    .position(|&elem| value_number(elem).is_nan()),
                _ => unreachable!("packed numeric slot is an array"),
            };
            if let Some(offset) = found {
                machine
                    .consume_fuel((offset + 1) as u64)
                    .map_err(EvalFailure::Runtime)?;
                return Ok(true);
            }
            machine
                .consume_fuel((chunk_end - cursor) as u64)
                .map_err(EvalFailure::Runtime)?;
            cursor = chunk_end;
        }
        return Ok(false);
    }
    Ok(packed_index_of(machine, slot, kind, start, length, needle)? >= 0.0)
}

#[cfg(test)]
mod tests {
    use bamts_bytecode::EcmaString;
    use bamts_native::Value;

    use super::super::super::test_support::{TestHost, blank_program, ordinary_object};
    use super::super::super::{allocate_array, allocate_string};
    use super::super::{get_index, value_number};
    use super::cancellable_stable_sort_indices;
    use crate::{
        ArrayElementKind, CancellationToken, EvalFailure, HeapEntry, Limits, Machine,
        RuntimeErrorKind,
    };

    fn stored_kind(machine: &Machine<'_, TestHost>, value: Value) -> Option<ArrayElementKind> {
        let slot = machine.runtime_slot(value).ok().flatten()?;
        match &machine.heap[slot] {
            HeapEntry::Array { kind, .. } => Some(*kind),
            _ => None,
        }
    }

    fn invoke(
        machine: &mut Machine<'_, TestHost>,
        receiver: Value,
        method: &str,
        args: &[Value],
    ) -> Result<Value, EvalFailure> {
        let constructor = machine.intrinsics.global("Array").unwrap();
        let prototype = machine.get_named_property(constructor, "prototype")?;
        let function = machine.get_named_property(prototype, method)?;
        machine.call_value(function, receiver, args)
    }

    #[test]
    fn packed_numeric_search_fast_paths_handle_zero_sign_nan_chunks_and_fuel() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let mut ints: Vec<Value> = (0..4200).map(Value::int32).collect();
        ints[4150] = Value::int32(0);
        let int_array = allocate_array(&mut machine, ints).unwrap();
        assert_eq!(
            stored_kind(&machine, int_array),
            Some(ArrayElementKind::Int32)
        );
        assert_eq!(
            invoke(&mut machine, int_array, "indexOf", &[Value::number(-0.0)]).unwrap(),
            Value::int32(0)
        );
        assert_eq!(
            invoke(
                &mut machine,
                int_array,
                "lastIndexOf",
                &[Value::number(-0.0)]
            )
            .unwrap(),
            Value::int32(4150)
        );
        assert_eq!(
            invoke(&mut machine, int_array, "includes", &[Value::number(-0.0)]).unwrap(),
            Value::TRUE
        );
        let text = allocate_string(&mut machine, EcmaString::encode("42")).unwrap();
        for needle in [
            Value::number(1.5),
            Value::number(f64::NAN),
            Value::number(f64::INFINITY),
            Value::number(3_000_000_000.0),
            text,
            Value::UNDEFINED,
        ] {
            assert_eq!(
                invoke(&mut machine, int_array, "indexOf", &[needle]).unwrap(),
                Value::int32(-1_i32 as u32)
            );
            assert_eq!(
                invoke(&mut machine, int_array, "lastIndexOf", &[needle]).unwrap(),
                Value::int32(-1_i32 as u32)
            );
            assert_eq!(
                invoke(&mut machine, int_array, "includes", &[needle]).unwrap(),
                Value::FALSE
            );
        }

        let mut nums: Vec<Value> = (0..4200)
            .map(|i| crate::number_value(i as f64 + 0.25))
            .collect();
        nums[10] = Value::number(-0.0);
        nums[4120] = Value::number(f64::NAN);
        let num_array = allocate_array(&mut machine, nums).unwrap();
        assert_eq!(
            stored_kind(&machine, num_array),
            Some(ArrayElementKind::Number)
        );
        assert_eq!(
            invoke(&mut machine, num_array, "indexOf", &[Value::int32(0)]).unwrap(),
            Value::int32(10)
        );
        assert_eq!(
            invoke(
                &mut machine,
                num_array,
                "indexOf",
                &[Value::number(f64::NAN)]
            )
            .unwrap(),
            Value::int32(-1_i32 as u32)
        );
        assert_eq!(
            invoke(
                &mut machine,
                num_array,
                "lastIndexOf",
                &[Value::number(f64::NAN)]
            )
            .unwrap(),
            Value::int32(-1_i32 as u32)
        );
        assert_eq!(
            invoke(
                &mut machine,
                num_array,
                "includes",
                &[Value::number(f64::NAN)]
            )
            .unwrap(),
            Value::TRUE
        );

        let mut tight_host = TestHost;
        let mut tight = Machine::new(
            &module,
            &mut tight_host,
            Limits {
                fuel: 5,
                ..Limits::default()
            },
        );
        let elems = (0..20).map(Value::int32).collect();
        let arr = allocate_array(&mut tight, elems).unwrap();
        assert!(matches!(
            invoke(&mut tight, arr, "indexOf", &[Value::int32(12)]),
            Err(EvalFailure::Runtime(RuntimeErrorKind::FuelExhausted { .. }))
        ));
    }

    #[test]
    fn array_producing_and_overwriting_builtins_preserve_narrow_element_kinds() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());

        let array_ctor = machine.intrinsics.global("Array").unwrap();
        let constructed = machine
            .construct_value(array_ctor, &[Value::int32(8)])
            .unwrap();
        assert_eq!(
            stored_kind(&machine, constructed),
            Some(ArrayElementKind::Any)
        );
        let filled = invoke(&mut machine, constructed, "fill", &[Value::int32(7)]).unwrap();
        assert_eq!(stored_kind(&machine, filled), Some(ArrayElementKind::Int32));

        let source = allocate_array(
            &mut machine,
            vec![Value::int32(10), Value::int32(2), Value::int32(1)],
        )
        .unwrap();
        let sliced = invoke(&mut machine, source, "slice", &[Value::int32(1)]).unwrap();
        assert_eq!(stored_kind(&machine, sliced), Some(ArrayElementKind::Int32));
        let reversed_bounds = invoke(
            &mut machine,
            source,
            "slice",
            &[Value::int32(2), Value::int32(1)],
        )
        .unwrap();
        assert_eq!(machine.array_length(reversed_bounds).unwrap(), 0);
        assert_eq!(
            stored_kind(&machine, reversed_bounds),
            Some(ArrayElementKind::Int32)
        );
        let reversed_copy = invoke(&mut machine, source, "toReversed", &[]).unwrap();
        assert_eq!(
            stored_kind(&machine, reversed_copy),
            Some(ArrayElementKind::Int32)
        );
        let sorted_copy = invoke(&mut machine, source, "toSorted", &[]).unwrap();
        assert_eq!(
            stored_kind(&machine, sorted_copy),
            Some(ArrayElementKind::Int32)
        );
        let joined_sorted = invoke(&mut machine, sorted_copy, "join", &[]).unwrap();
        assert_eq!(
            machine.string_value(joined_sorted),
            Some(EcmaString::encode("1,10,2"))
        );

        let spliced_copy = invoke(
            &mut machine,
            source,
            "toSpliced",
            &[Value::int32(1), Value::int32(1), Value::int32(99)],
        )
        .unwrap();
        assert_eq!(
            stored_kind(&machine, spliced_copy),
            Some(ArrayElementKind::Int32)
        );
        let with_int = invoke(
            &mut machine,
            source,
            "with",
            &[Value::int32(0), Value::int32(42)],
        )
        .unwrap();
        assert_eq!(
            stored_kind(&machine, with_int),
            Some(ArrayElementKind::Int32)
        );
        let with_float = invoke(
            &mut machine,
            source,
            "with",
            &[Value::int32(0), Value::number(2.5)],
        )
        .unwrap();
        assert_eq!(
            stored_kind(&machine, with_float),
            Some(ArrayElementKind::Number)
        );

        let of_method = machine.get_named_property(array_ctor, "of").unwrap();
        let of_array = machine
            .call_value(
                of_method,
                array_ctor,
                &[Value::int32(3), Value::int32(4), Value::int32(5)],
            )
            .unwrap();
        assert_eq!(
            stored_kind(&machine, of_array),
            Some(ArrayElementKind::Int32)
        );

        let array_like = ordinary_object(&mut machine);
        machine
            .set_data_property(array_like, "length", Value::int32(2))
            .unwrap();
        machine
            .set_data_property(array_like, "0", Value::int32(8))
            .unwrap();
        machine
            .set_data_property(array_like, "1", Value::int32(9))
            .unwrap();
        let from_method = machine.get_named_property(array_ctor, "from").unwrap();
        let from_array = machine
            .call_value(from_method, array_ctor, &[array_like])
            .unwrap();
        assert_eq!(
            stored_kind(&machine, from_array),
            Some(ArrayElementKind::Int32)
        );

        let sparse = allocate_array(
            &mut machine,
            vec![Value::int32(1), Value::HOLE, Value::int32(3)],
        )
        .unwrap();
        let sparse_slice = invoke(&mut machine, sparse, "slice", &[]).unwrap();
        assert_eq!(
            stored_kind(&machine, sparse_slice),
            Some(ArrayElementKind::Any)
        );

        let zero_pair =
            allocate_array(&mut machine, vec![Value::number(-0.0), Value::int32(0)]).unwrap();
        let sorted_zeros = invoke(&mut machine, zero_pair, "toSorted", &[]).unwrap();
        assert_eq!(
            stored_kind(&machine, sorted_zeros),
            Some(ArrayElementKind::Number)
        );
        let first_zero = get_index(&mut machine, sorted_zeros, 0).unwrap();
        let second_zero = get_index(&mut machine, sorted_zeros, 1).unwrap();
        assert!(value_number(first_zero).is_sign_negative());
        assert!(value_number(second_zero).is_sign_positive());
    }

    #[test]
    fn packed_numeric_sorting_checks_cancellation_during_merge_and_aborts_cleanly() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let token = CancellationToken::new();
        let machine =
            Machine::new_with_cancel(&module, &mut host, Limits::default(), token.clone());

        let reverse_keys: Vec<u32> = (0..64).rev().collect();
        let mut comparisons = 0usize;
        let token_in_cmp = token.clone();
        let outcome = cancellable_stable_sort_indices(&machine, reverse_keys.len(), |a, b| {
            comparisons += 1;
            if comparisons == 12 {
                token_in_cmp.cancel();
            }
            reverse_keys[a].cmp(&reverse_keys[b])
        });
        assert!(matches!(
            outcome,
            Err(EvalFailure::Runtime(RuntimeErrorKind::Cancelled))
        ));
        assert_eq!(comparisons, 12);

        let mut host2 = TestHost;
        let token2 = CancellationToken::new();
        let mut machine2 =
            Machine::new_with_cancel(&module, &mut host2, Limits::default(), token2.clone());
        let ints = allocate_array(
            &mut machine2,
            vec![
                Value::int32(10),
                Value::int32(2),
                Value::int32(1),
                Value::int32(20),
            ],
        )
        .unwrap();
        let nums = allocate_array(
            &mut machine2,
            vec![
                Value::number(10.5),
                Value::number(-0.0),
                Value::int32(0),
                Value::number(2.25),
            ],
        )
        .unwrap();
        token2.cancel();
        for (arr, method) in [
            (ints, "toSorted"),
            (ints, "sort"),
            (nums, "toSorted"),
            (nums, "sort"),
        ] {
            assert!(matches!(
                invoke(&mut machine2, arr, method, &[]),
                Err(EvalFailure::Runtime(RuntimeErrorKind::Cancelled))
            ));
        }
        assert_eq!(get_index(&mut machine2, ints, 0).unwrap(), Value::int32(10));
        assert_eq!(get_index(&mut machine2, ints, 1).unwrap(), Value::int32(2));
        assert_eq!(
            get_index(&mut machine2, nums, 0).unwrap(),
            Value::number(10.5)
        );
    }
}
