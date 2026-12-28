use crate::heap::Heap;
use std::collections::BTreeMap;

use bamts_native::{Decoded, Value};

use std::cmp::Ordering;
use std::mem::size_of;

use super::property_descriptor::descriptor_from_property;
use super::{
    allocate_array, allocate_string, argument, define_data, install_constructor_function,
    install_function, keep_root, length_of_array_like, number, range_error, to_integer_or_infinity,
    type_error, value_number, with_roots,
};
use crate::intrinsics::{BuiltinHandler, BuiltinOutcome, BuiltinTable, IteratorFamily};
use crate::{
    ArrayElementKind, EvalFailure, HeapEntry, Host, IterationKind, Machine, Property, PropertyKey,
    PropertyMap, RuntimeErrorKind,
};
use bamts_bytecode::{EcmaString, EcmaStringBuilder};

pub(super) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let prototype = builtins.array_prototype();
    let constructor = install_constructor_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "Array",
            length: 1,
            handler: constructor::<H>,
        },
    );
    builtins.set_constructor_prototype(heap, atoms, shapes, constructor, prototype);
    globals.insert(EcmaString::encode("Array"), constructor);
    for (name, length, handler) in [
        ("isArray", 1, is_array_method::<H> as BuiltinHandler<H>),
        ("from", 1, from::<H>),
        ("of", 0, of::<H>),
    ] {
        let function = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length,
                handler,
            },
        );
        define_static(heap, atoms, shapes, constructor, name, function);
    }
    for (name, length, handler) in [
        ("toString", 0, to_string::<H> as BuiltinHandler<H>),
        ("toLocaleString", 0, to_locale_string::<H>),
        ("copyWithin", 2, copy_within::<H>),
        ("push", 1, push::<H>),
        ("pop", 0, pop::<H>),
        ("shift", 0, shift::<H>),
        ("unshift", 1, unshift::<H>),
        ("slice", 2, slice::<H>),
        ("splice", 2, splice::<H>),
        ("concat", 1, concat::<H>),
        ("join", 1, join::<H>),
        ("indexOf", 1, index_of::<H>),
        ("lastIndexOf", 1, last_index_of::<H>),
        ("includes", 1, includes::<H>),
        ("find", 1, find::<H>),
        ("findIndex", 1, find_index::<H>),
        ("filter", 1, filter::<H>),
        ("map", 1, map::<H>),
        ("forEach", 1, for_each::<H>),
        ("reduce", 1, reduce::<H>),
        ("reduceRight", 1, reduce_right::<H>),
        ("some", 1, some::<H>),
        ("every", 1, every::<H>),
        ("sort", 1, sort::<H>),
        ("reverse", 0, reverse::<H>),
        ("flat", 0, flat::<H>),
        ("flatMap", 1, flat_map::<H>),
        ("fill", 1, fill::<H>),
    ] {
        let function = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length,
                handler,
            },
        );
        define_data(heap, atoms, shapes, prototype, name, function);
    }
    let species = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "get [Symbol.species]",
            length: 0,
            handler: super::regexp::species_getter::<H>,
        },
    );
    super::define_symbol_property(
        heap,
        shapes,
        constructor,
        builtins.symbol_species(),
        Property::Accessor {
            getter: Some(species),
            setter: None,
            enumerable: false,
            configurable: true,
        },
    );
    let keys = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "keys",
            length: 0,
            handler: keys_iterator::<H>,
        },
    );
    let values = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "values",
            length: 0,
            handler: values_iterator::<H>,
        },
    );
    let entries = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "entries",
            length: 0,
            handler: entries_iterator::<H>,
        },
    );
    define_data(heap, atoms, shapes, prototype, "keys", keys);
    define_data(heap, atoms, shapes, prototype, "values", values);
    define_data(heap, atoms, shapes, prototype, "entries", entries);
    let unscopables = super::super::push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: None,
            extensible: true,
            boxed_primitive: None,
        },
    );
    {
        let HeapEntry::Object { properties, .. } = &mut heap[super::heap_index(unscopables)] else {
            unreachable!()
        };
        for name in [
            "at",
            "copyWithin",
            "entries",
            "fill",
            "find",
            "findIndex",
            "findLast",
            "findLastIndex",
            "flat",
            "flatMap",
            "includes",
            "keys",
            "toReversed",
            "toSorted",
            "toSpliced",
            "values",
        ] {
            properties.insert(
                shapes,
                PropertyKey::Named(atoms.intern_str(name)),
                Property::Data {
                    value: Value::TRUE,
                    writable: true,
                    enumerable: true,
                    configurable: true,
                },
            );
        }
    }
    let HeapEntry::Array { properties, .. } = &mut heap[super::heap_index(prototype)] else {
        unreachable!()
    };
    properties.insert(
        shapes,
        PropertyKey::Symbol(super::heap_index(builtins.symbol_iterator()) as u32),
        super::builtin_property(values),
    );
    properties.insert(
        shapes,
        PropertyKey::Symbol(super::heap_index(builtins.symbol_unscopables()) as u32),
        Property::Data {
            value: unscopables,
            writable: false,
            enumerable: false,
            configurable: true,
        },
    );
    install_change_by_copy_and_from_async(heap, atoms, shapes, builtins, prototype, constructor);
}

fn define_static(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    constructor: Value,
    name: &str,
    value: Value,
) {
    let HeapEntry::NativeFunction { properties, .. } = &mut heap[super::heap_index(constructor)]
    else {
        panic!("Array constructor must be native")
    };
    properties.insert(
        shapes,
        PropertyKey::Named(atoms.intern_str(name)),
        super::builtin_property(value),
    );
}

/// The most elements a non-array receiver is read into a list for. A receiver may
/// claim a length of 2^53 - 1.
const MAX_ARRAY_LIKE_ELEMENTS: usize = 1 << 20;

/// Reads `this` as a list. Array methods are generic, so any object with a length
/// works; one that is not an array is read once, up front, with a missing index
/// kept as a hole.
pub(super) fn elements<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
) -> Result<Vec<Value>, EvalFailure> {
    let mut is_array = false;
    if let Some(slot) = machine.runtime_slot(this).map_err(EvalFailure::Runtime)?
        && let HeapEntry::Array { kind, elements, .. } = &machine.heap[slot]
    {
        is_array = true;
        if *kind != ArrayElementKind::Any || !elements.contains(&Value::HOLE) {
            return Ok(elements.clone());
        }
    }
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    // An array's length is what it already holds, however many of those are holes.
    if !is_array && length > MAX_ARRAY_LIKE_ELEMENTS {
        return Err(type_error("Array method received too long an array-like"));
    }
    let mut values = Vec::with_capacity(length);
    for index in 0..length {
        let key = index_key(&mut machine.atoms, index);
        values.push(if machine.internal_has_property(object, &key)? {
            machine.get_property_key(object, &key)?
        } else {
            Value::HOLE
        });
    }
    Ok(values)
}
fn to_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = machine.value_to_object(this)?;
    let join = machine.get_named_property(object, "join")?;
    let function = if machine.is_callable(join)? {
        join
    } else {
        machine.intrinsics.object_to_string()
    };
    Ok(BuiltinOutcome::Value(machine.call_value(
        function,
        object,
        &[],
    )?))
}
/// `Array.prototype.toLocaleString`: each element's own `toLocaleString`,
/// joined with a comma. ECMA-402 passes `locales` and `options` on to every
/// element. `object` stays rooted because every element can run user code.
fn to_locale_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let argument = |index: usize| args.get(index).copied().unwrap_or(Value::UNDEFINED);
    let forwarded = [argument(0), argument(1)];
    let joined = super::with_roots(machine, &[object], |machine, _| {
        guarded_join(machine, object, |machine| {
            locale_join(machine, object, &forwarded)
        })
    })?;
    Ok(BuiltinOutcome::Value(allocate_string(machine, joined)?))
}
fn locale_join<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    forwarded: &[Value],
) -> Result<EcmaString, EvalFailure> {
    let length = length_of_array_like(machine, object)?;
    let mut output = bamts_bytecode::EcmaStringBuilder::new();
    for index in 0..length {
        tick(machine)?;
        if index != 0 {
            output.push_unit(u16::from(b','));
        }
        let key = index_key(&mut machine.atoms, index);
        let element = machine.get_property_key(object, &key)?;
        if matches!(element.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            continue;
        }
        let method = machine.get_named_property(element, "toLocaleString")?;
        let text = machine.call_value(method, element, forwarded)?;
        for &unit in machine.coerce_string_observable(text)?.as_units() {
            output.push_unit(unit);
        }
    }
    Ok(output.finish())
}
/// `Array.prototype.copyWithin`. Each step reads and writes through the
/// object's own internal methods, so a hole deletes its destination and a
/// proxy or accessor observes every step in specification order.
fn copy_within<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let depth = machine.native_roots.len();
    machine.push_native_roots(depth, &[object]);
    let copied = copy_within_steps(machine, object, args);
    machine.pop_native_roots(depth);
    copied?;
    Ok(BuiltinOutcome::Value(object))
}
fn copy_within_steps<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    args: &[Value],
) -> Result<(), EvalFailure> {
    let length = length_of_array_like(machine, object)?;
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut to = relative_position(machine, target, length)?;
    let start = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut from = relative_position(machine, start, length)?;
    let end = match args.get(2).copied() {
        None | Some(Value::UNDEFINED) => length,
        Some(end) => relative_position(machine, end, length)?,
    };
    let mut count = end.saturating_sub(from).min(length - to);
    if count > 0
        && let Some((slot, _)) =
            packed_numeric_kind(machine, object, (from + count).max(to + count))
    {
        machine
            .consume_fuel(count as u64)
            .map_err(EvalFailure::Runtime)?;
        if let HeapEntry::Array { elements, .. } = &mut machine.heap[slot] {
            elements.copy_within(from..from + count, to);
        }
        return Ok(());
    }
    let backward = from < to && to < from + count;
    if backward && count > 0 {
        from += count - 1;
        to += count - 1;
    }
    while count > 0 {
        tick(machine)?;
        let from_key = index_key(&mut machine.atoms, from);
        let to_key = index_key(&mut machine.atoms, to);
        if machine.internal_has_property(object, &from_key)? {
            let value = machine.get_property_key(object, &from_key)?;
            machine.set_data_property_key(object, to_key, value)?;
        } else if !machine.internal_delete(object, &to_key)? {
            return Err(type_error("Cannot delete property during copyWithin"));
        }
        count -= 1;
        if count > 0 {
            if backward {
                from -= 1;
                to -= 1;
            } else {
                from += 1;
                to += 1;
            }
        }
    }
    Ok(())
}

fn keys_iterator<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    Ok(BuiltinOutcome::Value(super::collections::iterator(
        machine,
        object,
        IterationKind::Key(IteratorFamily::Array),
    )?))
}

fn values_iterator<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    Ok(BuiltinOutcome::Value(super::collections::iterator(
        machine,
        object,
        IterationKind::Value(IteratorFamily::Array),
    )?))
}

fn entries_iterator<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    Ok(BuiltinOutcome::Value(super::collections::iterator(
        machine,
        object,
        IterationKind::Entry(IteratorFamily::Array),
    )?))
}
const MAX_SAFE_INTEGER: f64 = 9_007_199_254_740_991.0;
const MAX_ARRAY_LENGTH: usize = u32::MAX as usize;

/// Replaces the baseline implementations of `at` and `findLast`, installs the
/// ES2023 copy-by-change family on `%Array.prototype%`, and installs
/// `Array.fromAsync` plus its hidden continuation targets on `%Array%`.
pub(super) fn install_change_by_copy_and_from_async<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    array_prototype: Value,
    array_constructor: Value,
) {
    for (name, length, handler) in [
        ("at", 1, at::<H> as BuiltinHandler<H>),
        ("findLast", 1, find_last::<H>),
        ("findLastIndex", 1, find_last_index::<H>),
        ("toReversed", 0, to_reversed::<H>),
        ("toSorted", 1, to_sorted::<H>),
        ("toSpliced", 2, to_spliced::<H>),
        ("with", 2, with::<H>),
    ] {
        let function = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length,
                handler,
            },
        );
        define_data(heap, atoms, shapes, array_prototype, name, function);
    }
    from_async::install_from_async(
        heap,
        atoms,
        shapes,
        builtins,
        array_prototype,
        array_constructor,
    );
}

pub(super) fn to_object<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<Value, EvalFailure> {
    machine.value_to_object(value)
}

pub(super) fn index_key(atoms: &mut crate::AtomTable, index: usize) -> PropertyKey {
    PropertyKey::Named(atoms.intern_str(&index.to_string()))
}

/// `ArrayCreate(length)` with a preflight before Rust allocates the backing
/// vector. Copy-by-change methods always create the intrinsic Array, never a
/// species-derived result.
pub(super) fn array_create<H: Host>(
    machine: &mut Machine<'_, H>,
    length: usize,
) -> Result<Value, EvalFailure> {
    if length > MAX_ARRAY_LENGTH {
        return Err(range_error("Invalid array length"));
    }
    let bytes = length
        .checked_mul(size_of::<Value>())
        .ok_or(EvalFailure::Runtime(
            RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            },
        ))?;
    if bytes > machine.limits.max_heap_bytes {
        return Err(EvalFailure::Runtime(
            RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            },
        ));
    }
    let mut elements = Vec::new();
    elements.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    elements.resize(length, Value::HOLE);
    allocate_array(machine, elements)
}

pub(super) fn create_data_property<H: Host>(
    machine: &mut Machine<'_, H>,
    array: Value,
    index: usize,
    value: Value,
) -> Result<(), EvalFailure> {
    let Some(slot) = machine.runtime_slot(array).map_err(EvalFailure::Runtime)? else {
        let key = index_key(&mut machine.atoms, index);
        return machine.create_data_property_key(array, key, value);
    };
    if index < MAX_ARRAY_LENGTH
        && let HeapEntry::Array {
            elements,
            properties,
            extensible,
            ..
        } = &machine.heap[slot]
        && property_map_is_empty(properties)
    {
        let length = elements.len();
        let extensible = *extensible;
        if index < length {
            let replacing_hole = elements[index] == Value::HOLE;
            if replacing_hole && !extensible {
                return Err(type_error("Cannot add property to non-extensible array"));
            }
            machine.store_element(slot, index, value);
            return Ok(());
        }
        while machine.array_length(array)? < index {
            machine.array_push(array, Value::HOLE)?;
        }
        return machine.array_push(array, value);
    }
    let key = index_key(&mut machine.atoms, index);
    let array_state = match &machine.heap[slot] {
        HeapEntry::Array {
            elements,
            properties,
            extensible,
            ..
        } => Some((
            elements.len(),
            properties.contains_key(&machine.shapes, &key),
            *extensible,
        )),
        _ => None,
    };
    let Some((length, explicit_descriptor, extensible)) = array_state else {
        return machine.create_data_property_key(array, key, value);
    };
    if explicit_descriptor || index >= MAX_ARRAY_LENGTH {
        return machine.create_data_property_key(array, key, value);
    }
    if index < length {
        let replacing_hole = match &machine.heap[slot] {
            HeapEntry::Array { elements, .. } => elements[index] == Value::HOLE,
            _ => unreachable!("array was matched above"),
        };
        if replacing_hole && !extensible {
            return Err(type_error("Cannot add property to non-extensible array"));
        }
        machine.store_element(slot, index, value);
        return Ok(());
    }
    while machine.array_length(array)? < index {
        machine.array_push(array, Value::HOLE)?;
    }
    machine.array_push(array, value)
}

fn relative_position_float(relative: f64, length: usize) -> f64 {
    if relative < 0.0 {
        length as f64 + relative
    } else {
        relative
    }
}

fn clamped_start(relative: f64, length: usize) -> usize {
    if relative == f64::NEG_INFINITY {
        0
    } else if relative < 0.0 {
        (length as f64 + relative).max(0.0) as usize
    } else {
        relative.min(length as f64) as usize
    }
}

fn at<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let relative = to_integer_or_infinity(machine, argument(args, 0))?;
    let index = relative_position_float(relative, length);
    if index < 0.0 || index >= length as f64 {
        return Ok(BuiltinOutcome::Value(Value::UNDEFINED));
    }
    Ok(BuiltinOutcome::Value(get_index(
        machine,
        object,
        index as usize,
    )?))
}

fn find_via_predicate<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    length: usize,
    predicate: Value,
    this_arg: Value,
) -> Result<Option<(usize, Value)>, EvalFailure> {
    if !machine.is_callable(predicate)? {
        return Err(type_error("Array predicate is not callable"));
    }
    for index in (0..length).rev() {
        tick(machine)?;
        let key = index_key(&mut machine.atoms, index);
        let value = machine.get_property_key(object, &key)?;
        if machine.call_truthy(
            predicate,
            this_arg,
            &[value, crate::number_value(index as f64), object],
        )? {
            return Ok(Some((index, value)));
        }
    }
    Ok(None)
}

fn find_last<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let found = find_via_predicate(
        machine,
        object,
        length,
        argument(args, 0),
        argument(args, 1),
    )?;
    Ok(BuiltinOutcome::Value(
        found.map_or(Value::UNDEFINED, |(_, value)| value),
    ))
}

fn find_last_index<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let found = find_via_predicate(
        machine,
        object,
        length,
        argument(args, 0),
        argument(args, 1),
    )?;
    Ok(BuiltinOutcome::Value(crate::number_value(
        found.map_or(-1.0, |(index, _)| index as f64),
    )))
}

fn to_reversed<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let result = array_create(machine, length)?;
    if let Some((source_slot, _)) = packed_numeric_kind(machine, object, length)
        && let Some(result_slot) = plain_writable_target_slot(machine, result, length)
        && source_slot != result_slot
    {
        machine
            .consume_fuel(length as u64)
            .map_err(EvalFailure::Runtime)?;
        let mut reversed = Vec::new();
        reversed.try_reserve_exact(length).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            })
        })?;
        if let HeapEntry::Array { elements, .. } = &machine.heap[source_slot] {
            reversed.extend(elements[..length].iter().rev().copied());
        }
        machine.replace_element_vector(result_slot, reversed);
        return Ok(BuiltinOutcome::Value(result));
    }
    for index in 0..length {
        tick(machine)?;
        let value = get_index(machine, object, length - index - 1)?;
        create_data_property(machine, result, index, value)?;
    }
    recompute_array_element_kind(machine, result);
    Ok(BuiltinOutcome::Value(result))
}

fn compare_array_elements<H: Host>(
    machine: &mut Machine<'_, H>,
    left: Value,
    right: Value,
    comparator: Option<Value>,
) -> Result<Ordering, EvalFailure> {
    if left == Value::UNDEFINED && right == Value::UNDEFINED {
        return Ok(Ordering::Equal);
    }
    if left == Value::UNDEFINED {
        return Ok(Ordering::Greater);
    }
    if right == Value::UNDEFINED {
        return Ok(Ordering::Less);
    }
    if let Some(comparator) = comparator {
        let result = machine.call_value(comparator, Value::UNDEFINED, &[left, right])?;
        let result = number(machine, result)?;
        return Ok(if result.is_nan() || result == 0.0 {
            Ordering::Equal
        } else if result < 0.0 {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    let left = machine.coerce_string_observable(left)?;
    let right = machine.coerce_string_observable(right)?;
    Ok(left.as_units().cmp(right.as_units()))
}

/// Stable insertion sort permits comparator calls to return `Result`. Unlike a
/// `sort_by` closure that stores the first error and returns `Equal`, this stops
/// immediately after abrupt completion as SortIndexedProperties requires.
fn stable_sort<H: Host>(
    machine: &mut Machine<'_, H>,
    values: &mut [Value],
    comparator: Option<Value>,
) -> Result<(), EvalFailure> {
    // The comparator can remove these from wherever they came from.
    for value in values.iter() {
        machine.keep_temporary(*value);
    }
    for end in 1..values.len() {
        let mut index = end;
        while index > 0 {
            // This sort takes quadratic steps, and a charge for each would make a
            // short array run out of fuel. A comparator pays for its own work.
            machine.check_cancel().map_err(EvalFailure::Runtime)?;
            let comparison = machine.hold_temporaries(&[]);
            let order =
                compare_array_elements(machine, values[index], values[index - 1], comparator)?;
            machine.release_temporaries(comparison);
            if order != Ordering::Less {
                break;
            }
            values.swap(index, index - 1);
            index -= 1;
        }
    }
    Ok(())
}

fn to_sorted<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let comparator = match argument(args, 0) {
        Value::UNDEFINED => None,
        value if machine.is_callable(value)? => Some(value),
        _ => return Err(type_error("Array comparator is not callable")),
    };
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let result = array_create(machine, length)?;
    if comparator.is_none()
        && let Some((source_slot, source_kind)) = packed_numeric_kind(machine, object, length)
        && let Some(result_slot) = plain_writable_target_slot(machine, result, length)
        && source_slot != result_slot
    {
        machine
            .consume_fuel(length as u64)
            .map_err(EvalFailure::Runtime)?;
        let sorted = packed_default_sorted_values(machine, source_slot, source_kind, length)?;
        machine.replace_element_vector(result_slot, sorted);
        return Ok(BuiltinOutcome::Value(result));
    }
    let mut values = Vec::new();
    values.try_reserve_exact(length).map_err(|_| {
        EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
            limit: machine.limits.max_heap_bytes,
        })
    })?;
    if let Some((source_slot, _)) = packed_numeric_kind(machine, object, length) {
        machine
            .consume_fuel(length as u64)
            .map_err(EvalFailure::Runtime)?;
        if let HeapEntry::Array { elements, .. } = &machine.heap[source_slot] {
            values.extend_from_slice(&elements[..length]);
        }
    } else {
        for index in 0..length {
            tick(machine)?;
            values.push(get_index(machine, object, index)?);
        }
    }
    stable_sort(machine, &mut values, comparator)?;
    if let Some(result_slot) = plain_writable_target_slot(machine, result, length) {
        machine.replace_element_vector(result_slot, values);
        return Ok(BuiltinOutcome::Value(result));
    }
    for (index, value) in values.into_iter().enumerate() {
        create_data_property(machine, result, index, value)?;
    }
    recompute_array_element_kind(machine, result);
    Ok(BuiltinOutcome::Value(result))
}

fn to_spliced<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let relative_start = to_integer_or_infinity(machine, argument(args, 0))?;
    let actual_start = clamped_start(relative_start, length);
    let insert_count = args.len().saturating_sub(2);
    let skip_count = if args.is_empty() {
        0
    } else if args.len() == 1 {
        length - actual_start
    } else {
        let relative = to_integer_or_infinity(machine, args[1])?;
        if relative <= 0.0 {
            0
        } else {
            relative.min((length - actual_start) as f64) as usize
        }
    };
    let new_length = length
        .checked_sub(skip_count)
        .and_then(|remaining| remaining.checked_add(insert_count))
        .ok_or_else(|| type_error("Array length exceeds safe integer range"))?;
    if new_length as f64 > MAX_SAFE_INTEGER {
        return Err(type_error("Array length exceeds safe integer range"));
    }
    let result = array_create(machine, new_length)?;
    if let Some((source_slot, _)) = packed_numeric_kind(machine, object, length)
        && let Some(result_slot) = plain_writable_target_slot(machine, result, new_length)
        && source_slot != result_slot
    {
        machine
            .consume_fuel((length - skip_count) as u64)
            .map_err(EvalFailure::Runtime)?;
        let mut spliced = Vec::new();
        spliced.try_reserve_exact(new_length).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            })
        })?;
        if let HeapEntry::Array { elements, .. } = &machine.heap[source_slot] {
            spliced.extend_from_slice(&elements[..actual_start]);
            spliced.extend(args.iter().copied().skip(2));
            spliced.extend_from_slice(&elements[actual_start + skip_count..length]);
        }
        machine.replace_element_vector(result_slot, spliced);
        return Ok(BuiltinOutcome::Value(result));
    }
    let mut destination = 0;
    while destination < actual_start {
        tick(machine)?;
        let value = get_index(machine, object, destination)?;
        create_data_property(machine, result, destination, value)?;
        destination += 1;
    }
    for value in args.iter().copied().skip(2) {
        create_data_property(machine, result, destination, value)?;
        destination += 1;
    }
    let mut source = actual_start + skip_count;
    while destination < new_length {
        tick(machine)?;
        let value = get_index(machine, object, source)?;
        create_data_property(machine, result, destination, value)?;
        destination += 1;
        source += 1;
    }
    recompute_array_element_kind(machine, result);
    Ok(BuiltinOutcome::Value(result))
}

fn with<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let length = length_of_array_like(machine, object)?;
    let relative = to_integer_or_infinity(machine, argument(args, 0))?;
    let actual = relative_position_float(relative, length);
    if actual < 0.0 || actual >= length as f64 {
        return Err(range_error("Array index is out of range"));
    }
    let actual = actual as usize;
    let result = array_create(machine, length)?;
    let replacement = argument(args, 1);
    if let Some((source_slot, _)) = packed_numeric_kind(machine, object, length)
        && let Some(result_slot) = plain_writable_target_slot(machine, result, length)
        && source_slot != result_slot
    {
        machine
            .consume_fuel(length as u64)
            .map_err(EvalFailure::Runtime)?;
        let mut updated = Vec::new();
        updated.try_reserve_exact(length).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: machine.limits.max_heap_bytes,
            })
        })?;
        if let HeapEntry::Array { elements, .. } = &machine.heap[source_slot] {
            updated.extend_from_slice(&elements[..length]);
        }
        updated[actual] = replacement;
        machine.replace_element_vector(result_slot, updated);
        return Ok(BuiltinOutcome::Value(result));
    }
    for index in 0..length {
        tick(machine)?;
        let value = if index == actual {
            replacement
        } else {
            get_index(machine, object, index)?
        };
        create_data_property(machine, result, index, value)?;
    }
    recompute_array_element_kind(machine, result);
    Ok(BuiltinOutcome::Value(result))
}

const MAX_SAFE_ARRAY_LENGTH: usize = 9_007_199_254_740_991;
/// How deeply `flat` follows nested arrays before treating the input as cyclic.
const MAX_FLATTEN_DEPTH: usize = 4096;

/// Charges one step, so a claimed length of 2^53 - 1 ends in fuel exhaustion
/// rather than a loop nothing can interrupt.
pub(super) fn tick<H: Host>(machine: &mut Machine<'_, H>) -> Result<(), EvalFailure> {
    machine.consume_fuel(1).map_err(EvalFailure::Runtime)
}

fn dense_element<H: Host>(machine: &Machine<'_, H>, object: Value, index: usize) -> Option<Value> {
    let slot = machine.runtime_slot(object).ok().flatten()?;
    let HeapEntry::Array { elements, .. } = &machine.heap[slot] else {
        return None;
    };
    elements
        .get(index)
        .copied()
        .filter(|element| *element != Value::HOLE)
}

fn has_index<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    index: usize,
) -> Result<bool, EvalFailure> {
    if dense_element(machine, object, index).is_some() {
        return Ok(true);
    }
    let key = index_key(&mut machine.atoms, index);
    machine.internal_has_property(object, &key)
}

pub(super) fn get_index<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    index: usize,
) -> Result<Value, EvalFailure> {
    if let Some(value) = dense_element(machine, object, index) {
        return Ok(value);
    }
    let key = index_key(&mut machine.atoms, index);
    machine.get_property_key(object, &key)
}

fn set_index<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    index: usize,
    value: Value,
) -> Result<(), EvalFailure> {
    if dense_element(machine, object, index).is_some() {
        let slot = machine
            .runtime_slot(object)
            .map_err(EvalFailure::Runtime)?
            .expect("a dense element belongs to a runtime array");
        machine.store_element(slot, index, value);
        return Ok(());
    }
    let key = index_key(&mut machine.atoms, index);
    machine.set_data_property_key(object, key, value)
}

fn delete_index<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    index: usize,
) -> Result<(), EvalFailure> {
    let key = index_key(&mut machine.atoms, index);
    if machine.internal_delete(object, &key)? {
        Ok(())
    } else {
        Err(type_error("Cannot delete array element"))
    }
}

/// `CreateDataPropertyOrThrow`. A species can construct anything, proxies
/// included, so only a real Array takes the direct path.
fn create_index<H: Host>(
    machine: &mut Machine<'_, H>,
    target: Value,
    index: usize,
    value: Value,
) -> Result<(), EvalFailure> {
    if machine.array_len(target)?.is_some() {
        return create_data_property(machine, target, index, value);
    }
    let descriptor = descriptor_from_property(Property::Data {
        value,
        writable: true,
        enumerable: true,
        configurable: true,
    });
    let key = index_key(&mut machine.atoms, index);
    if machine.internal_define_own_property(target, key, descriptor)? {
        Ok(())
    } else {
        Err(type_error("Cannot define array element"))
    }
}

fn set_length<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    length: usize,
) -> Result<(), EvalFailure> {
    machine.set_data_property(object, "length", crate::number_value(length as f64))
}

/// `IsArray`, which sees through proxies and throws on a revoked one.
pub(crate) fn is_array<H: Host>(
    machine: &Machine<'_, H>,
    value: Value,
) -> Result<bool, EvalFailure> {
    let mut current = value;
    loop {
        let index = machine
            .runtime_slot(current)
            .map_err(EvalFailure::Runtime)?;
        match index.map(|index| &machine.heap[index]) {
            Some(HeapEntry::Array { .. }) => return Ok(true),
            Some(HeapEntry::Proxy { record }) => match record.live_target() {
                Some(target) => current = target,
                None => return Err(type_error("IsArray on a revoked proxy")),
            },
            _ => return Ok(false),
        }
    }
}

fn array_species_create<H: Host>(
    machine: &mut Machine<'_, H>,
    original: Value,
    length: usize,
) -> Result<Value, EvalFailure> {
    if !is_array(machine, original)? {
        return array_create(machine, length);
    }
    let mut constructor = machine.get_named_property(original, "constructor")?;
    if machine.is_object(constructor) {
        let key = machine.property_key_from_value(machine.intrinsics.builtins.symbol_species())?;
        constructor = machine.get_property_key(constructor, &key)?;
        if constructor == Value::NULL {
            constructor = Value::UNDEFINED;
        }
    }
    if constructor == Value::UNDEFINED {
        return array_create(machine, length);
    }
    if !machine.is_constructor(constructor)? {
        return Err(type_error("Array species is not a constructor"));
    }
    machine.construct_value(constructor, &[crate::number_value(length as f64)])
}

fn require_callable<H: Host>(machine: &Machine<'_, H>, callback: Value) -> Result<(), EvalFailure> {
    if machine.is_callable(callback)? {
        Ok(())
    } else {
        Err(type_error("Array callback is not callable"))
    }
}

/// The clamped position a relative argument names, with user conversion running
/// in specification order.
pub(super) fn relative_position<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
    length: usize,
) -> Result<usize, EvalFailure> {
    let relative = to_integer_or_infinity(machine, value)?;
    let length = length as f64;
    Ok(if relative < 0.0 {
        (length + relative).max(0.0) as usize
    } else {
        relative.min(length) as usize
    })
}

pub(super) fn push<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, _| {
        let mut length = length_of_array_like(machine, object)?;
        if length.saturating_add(args.len()) > MAX_SAFE_ARRAY_LENGTH {
            return Err(type_error("Array length exceeds the safe integer limit"));
        }
        for &value in args {
            let key = index_key(&mut machine.atoms, length);
            machine.set_data_property_key(object, key, value)?;
            length += 1;
        }
        set_length(machine, object, length)?;
        Ok(crate::number_value(length as f64))
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn pop<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        if length == 0 {
            set_length(machine, object, 0)?;
            return Ok(Value::UNDEFINED);
        }
        let index = length - 1;
        let element = get_index(machine, object, index)?;
        keep_root(machine, depth, element);
        delete_index(machine, object, index)?;
        set_length(machine, object, index)?;
        Ok(element)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn shift<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        if length == 0 {
            set_length(machine, object, 0)?;
            return Ok(Value::UNDEFINED);
        }
        let first = get_index(machine, object, 0)?;
        keep_root(machine, depth, first);
        for from in 1..length {
            tick(machine)?;
            move_element(machine, object, from, from - 1)?;
        }
        delete_index(machine, object, length - 1)?;
        set_length(machine, object, length - 1)?;
        Ok(first)
    })
    .map(BuiltinOutcome::Value)
}

/// One step of a shifting loop: the destination takes the source's value, or is
/// deleted when the source is absent.
fn move_element<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    from: usize,
    to: usize,
) -> Result<(), EvalFailure> {
    if has_index(machine, object, from)? {
        let value = get_index(machine, object, from)?;
        set_index(machine, object, to, value)
    } else {
        delete_index(machine, object, to)
    }
}

pub(super) fn unshift<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        let count = args.len();
        if count > 0 {
            if length.saturating_add(count) > MAX_SAFE_ARRAY_LENGTH {
                return Err(type_error("Array length exceeds the safe integer limit"));
            }
            for index in (0..length).rev() {
                tick(machine)?;
                move_element(machine, object, index, index + count)?;
            }
            for (index, &value) in args.iter().enumerate() {
                set_index(machine, object, index, value)?;
            }
        }
        set_length(machine, object, length + count)?;
        Ok(crate::number_value((length + count) as f64))
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn slice<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        let start = relative_position(machine, argument(args, 0), length)?;
        let end = match argument(args, 1) {
            Value::UNDEFINED => length,
            end => relative_position(machine, end, length)?,
        };
        let count = end.saturating_sub(start);
        let target = array_species_create(machine, object, count)?;
        keep_root(machine, depth, target);
        if count > 0
            && let Some((source_slot, _)) = packed_numeric_kind(machine, object, end)
            && let Some(target_slot) = plain_writable_target_slot(machine, target, count)
            && source_slot != target_slot
        {
            machine
                .consume_fuel(count as u64)
                .map_err(EvalFailure::Runtime)?;
            let mut copied = Vec::new();
            copied.try_reserve_exact(count).map_err(|_| {
                EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                    limit: machine.limits.max_heap_bytes,
                })
            })?;
            if let HeapEntry::Array { elements, .. } = &machine.heap[source_slot] {
                copied.extend_from_slice(&elements[start..end]);
            }
            machine.replace_element_vector(target_slot, copied);
            return Ok(target);
        }
        let mut to = 0;
        for from in start..end {
            tick(machine)?;
            if has_index(machine, object, from)? {
                let value = get_index(machine, object, from)?;
                create_index(machine, target, to, value)?;
            }
            to += 1;
        }
        set_length(machine, target, to)?;
        recompute_array_element_kind(machine, target);
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn splice<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        let start = relative_position(machine, argument(args, 0), length)?;
        let items = args.get(2..).unwrap_or_default();
        let delete_count = match args.len() {
            0 => 0,
            1 => length - start,
            _ => {
                let requested = to_integer_or_infinity(machine, args[1])?;
                requested.clamp(0.0, (length - start) as f64) as usize
            }
        };
        if (length + items.len()).saturating_sub(delete_count) > MAX_SAFE_ARRAY_LENGTH {
            return Err(type_error("Array length exceeds the safe integer limit"));
        }
        let removed = array_species_create(machine, object, delete_count)?;
        keep_root(machine, depth, removed);
        for offset in 0..delete_count {
            tick(machine)?;
            let from = start + offset;
            if has_index(machine, object, from)? {
                let value = get_index(machine, object, from)?;
                create_index(machine, removed, offset, value)?;
            }
        }
        set_length(machine, removed, delete_count)?;
        recompute_array_element_kind(machine, removed);
        let new_length = length - delete_count + items.len();
        if items.len() < delete_count {
            for index in start..length - delete_count {
                tick(machine)?;
                move_element(machine, object, index + delete_count, index + items.len())?;
            }
            for index in (new_length..length).rev() {
                tick(machine)?;
                delete_index(machine, object, index)?;
            }
        } else if items.len() > delete_count {
            for index in (start..length - delete_count).rev() {
                tick(machine)?;
                move_element(machine, object, index + delete_count, index + items.len())?;
            }
        }
        for (offset, &value) in items.iter().enumerate() {
            set_index(machine, object, start + offset, value)?;
        }
        set_length(machine, object, new_length)?;
        Ok(removed)
    })
    .map(BuiltinOutcome::Value)
}

/// `IsConcatSpreadable`: the symbol wins, and an array spreads by default.
fn is_concat_spreadable<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<bool, EvalFailure> {
    if !machine.is_object(value) {
        return Ok(false);
    }
    let symbol = machine.intrinsics.builtins.symbol_is_concat_spreadable();
    let key = machine.property_key_from_value(symbol)?;
    let spreadable = machine.get_property_key(value, &key)?;
    if spreadable != Value::UNDEFINED {
        return Ok(machine.to_boolean(spreadable));
    }
    is_array(machine, value)
}

pub(super) fn concat<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let target = array_species_create(machine, object, 0)?;
        keep_root(machine, depth, target);
        let mut to: usize = 0;
        for item in std::iter::once(object).chain(args.iter().copied()) {
            if is_concat_spreadable(machine, item)? {
                let length = length_of_array_like(machine, item)?;
                if to.saturating_add(length) > MAX_SAFE_ARRAY_LENGTH {
                    return Err(type_error("Array length exceeds the safe integer limit"));
                }
                for from in 0..length {
                    tick(machine)?;
                    if has_index(machine, item, from)? {
                        let value = get_index(machine, item, from)?;
                        create_index(machine, target, to, value)?;
                    }
                    to += 1;
                }
            } else {
                if to >= MAX_SAFE_ARRAY_LENGTH {
                    return Err(type_error("Array length exceeds the safe integer limit"));
                }
                create_index(machine, target, to, item)?;
                to += 1;
            }
        }
        set_length(machine, target, to)?;
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

fn append(output: &mut EcmaStringBuilder, text: &EcmaString) {
    for &unit in text.as_units() {
        output.push_unit(unit);
    }
}

/// Runs a join over `object`, which an array reached again through its own
/// elements contributes nothing to. Nothing else stops that recursion: it passes
/// through native code, so no activation limit applies.
pub(super) fn guarded_join<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    body: impl FnOnce(&mut Machine<'_, H>) -> Result<EcmaString, EvalFailure>,
) -> Result<EcmaString, EvalFailure> {
    if machine.array_join_stack.contains(&object) {
        return Ok(EcmaString::default());
    }
    machine.array_join_stack.push(object);
    let result = body(machine);
    machine.array_join_stack.pop();
    result
}

pub(super) fn join<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let joined = with_roots(machine, &[object], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        let separator = match argument(args, 0) {
            Value::UNDEFINED => EcmaString::encode(","),
            separator => machine.coerce_string_observable(separator)?,
        };
        guarded_join(machine, object, |machine| {
            if let Some((slot, _)) = packed_numeric_kind(machine, object, length) {
                let mut output = EcmaStringBuilder::new();
                let mut cursor = 0;
                while cursor < length {
                    let chunk_end = (cursor + PACKED_SCAN_CHUNK).min(length);
                    machine
                        .consume_fuel((chunk_end - cursor) as u64)
                        .map_err(EvalFailure::Runtime)?;
                    let HeapEntry::Array { elements, .. } = &machine.heap[slot] else {
                        unreachable!("packed numeric slot is an array");
                    };
                    for (offset, &element) in elements[cursor..chunk_end].iter().enumerate() {
                        if cursor + offset != 0 {
                            append(&mut output, &separator);
                        }
                        match element.decode() {
                            Some(Decoded::Int32(bits)) => {
                                push_int32_ascii(&mut output, bits as i32)
                            }
                            Some(Decoded::Number(num)) => {
                                output.push_utf8(&crate::format_number(num));
                            }
                            _ => unreachable!("packed numeric array holds only numbers"),
                        }
                    }
                    cursor = chunk_end;
                }
                return Ok(output.finish());
            }
            let mut output = EcmaStringBuilder::new();
            for index in 0..length {
                tick(machine)?;
                if index != 0 {
                    append(&mut output, &separator);
                }
                let element = get_index(machine, object, index)?;
                if !matches!(element.decode(), Some(Decoded::Undefined | Decoded::Null)) {
                    append(&mut output, &machine.coerce_string_observable(element)?);
                }
            }
            Ok(output.finish())
        })
    })?;
    Ok(BuiltinOutcome::Value(allocate_string(machine, joined)?))
}

/// The first position `fromIndex` selects, or `None` when it is past the end.
fn start_index<H: Host>(
    machine: &mut Machine<'_, H>,
    from_index: Value,
    length: usize,
) -> Result<Option<usize>, EvalFailure> {
    let relative = to_integer_or_infinity(machine, from_index)?;
    if relative == f64::INFINITY {
        return Ok(None);
    }
    Ok(Some(if relative >= 0.0 {
        relative as usize
    } else {
        (length as f64 + relative).max(0.0) as usize
    }))
}

pub(super) fn index_of<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let needle = argument(args, 0);
    with_roots(machine, &[object, needle], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        if length == 0 {
            return Ok(-1.0);
        }
        let Some(start) = start_index(machine, argument(args, 1), length)? else {
            return Ok(-1.0);
        };
        if start >= length {
            return Ok(-1.0);
        }
        if let Some((slot, kind)) = packed_numeric_kind(machine, object, length) {
            return packed_index_of(machine, slot, kind, start, length, needle);
        }
        for index in start..length {
            tick(machine)?;
            if has_index(machine, object, index)? {
                let element = get_index(machine, object, index)?;
                if machine.strict_equal(element, needle) {
                    return Ok(index as f64);
                }
            }
        }
        Ok(-1.0)
    })
    .map(|found| BuiltinOutcome::Value(crate::number_value(found)))
}

pub(super) fn last_index_of<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let needle = argument(args, 0);
    with_roots(machine, &[object, needle], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        if length == 0 {
            return Ok(-1.0);
        }
        let relative = if args.len() > 1 {
            to_integer_or_infinity(machine, args[1])?
        } else {
            (length - 1) as f64
        };
        let position = if relative >= 0.0 {
            relative.min((length - 1) as f64)
        } else {
            length as f64 + relative
        };
        if position < 0.0 {
            return Ok(-1.0);
        }
        let mut index = position as usize;
        if let Some((slot, kind)) = packed_numeric_kind(machine, object, length) {
            return packed_last_index_of(machine, slot, kind, index, needle);
        }
        loop {
            tick(machine)?;
            if has_index(machine, object, index)? {
                let element = get_index(machine, object, index)?;
                if machine.strict_equal(element, needle) {
                    return Ok(index as f64);
                }
            }
            if index == 0 {
                return Ok(-1.0);
            }
            index -= 1;
        }
    })
    .map(|found| BuiltinOutcome::Value(crate::number_value(found)))
}

pub(super) fn includes<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let needle = argument(args, 0);
    with_roots(machine, &[object, needle], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        if length == 0 {
            return Ok(false);
        }
        let Some(start) = start_index(machine, argument(args, 1), length)? else {
            return Ok(false);
        };
        if start >= length {
            return Ok(false);
        }
        if let Some((slot, kind)) = packed_numeric_kind(machine, object, length) {
            return packed_includes(machine, slot, kind, start, length, needle);
        }
        for index in start..length {
            tick(machine)?;
            let element = get_index(machine, object, index)?;
            if machine.same_value_zero(element, needle) {
                return Ok(true);
            }
        }
        Ok(false)
    })
    .map(|found| BuiltinOutcome::Value(Value::boolean(found)))
}

/// Which element-wise method is running. The loop is one algorithm with a
/// different reaction to each callback result.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Iteration {
    ForEach,
    Map,
    Filter,
    Some,
    Every,
}

fn iterate<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    iteration: Iteration,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let (callback, this_arg) = (argument(args, 0), argument(args, 1));
    with_roots(machine, &[object, callback, this_arg], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        require_callable(machine, callback)?;
        let target = match iteration {
            Iteration::Map => array_species_create(machine, object, length)?,
            Iteration::Filter => array_species_create(machine, object, 0)?,
            _ => Value::UNDEFINED,
        };
        keep_root(machine, depth, target);
        let mut selected = 0;
        for index in 0..length {
            tick(machine)?;
            if !has_index(machine, object, index)? {
                continue;
            }
            let value = get_index(machine, object, index)?;
            machine.refresh_native_roots(depth, &[object, callback, this_arg, target, value]);
            let position = crate::number_value(index as f64);
            let result = machine.call_callback(callback, this_arg, &[value, position, object])?;
            match iteration {
                Iteration::ForEach => {}
                Iteration::Map => create_index(machine, target, index, result)?,
                Iteration::Filter => {
                    if machine.to_boolean(result) {
                        create_index(machine, target, selected, value)?;
                        selected += 1;
                    }
                }
                Iteration::Some => {
                    if machine.to_boolean(result) {
                        return Ok(Value::TRUE);
                    }
                }
                Iteration::Every => {
                    if !machine.to_boolean(result) {
                        return Ok(Value::FALSE);
                    }
                }
            }
        }
        if iteration == Iteration::Map {
            recompute_array_element_kind(machine, target);
        }
        Ok(match iteration {
            Iteration::ForEach => Value::UNDEFINED,
            Iteration::Map | Iteration::Filter => target,
            Iteration::Some => Value::FALSE,
            Iteration::Every => Value::TRUE,
        })
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn for_each<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    iterate(machine, this, args, Iteration::ForEach)
}

pub(super) fn map<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    iterate(machine, this, args, Iteration::Map)
}

pub(super) fn filter<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    iterate(machine, this, args, Iteration::Filter)
}

pub(super) fn some<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    iterate(machine, this, args, Iteration::Some)
}

pub(super) fn every<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    iterate(machine, this, args, Iteration::Every)
}

/// `find` and `findIndex` visit holes, unlike the methods above.
fn find_from<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    want_index: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let (callback, this_arg) = (argument(args, 0), argument(args, 1));
    with_roots(machine, &[object, callback, this_arg], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        require_callable(machine, callback)?;
        for index in 0..length {
            tick(machine)?;
            let value = get_index(machine, object, index)?;
            machine.refresh_native_roots(depth, &[object, callback, this_arg, value]);
            let position = crate::number_value(index as f64);
            let result = machine.call_callback(callback, this_arg, &[value, position, object])?;
            if machine.to_boolean(result) {
                return Ok(if want_index { position } else { value });
            }
        }
        Ok(if want_index {
            crate::number_value(-1.0)
        } else {
            Value::UNDEFINED
        })
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn find<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    find_from(machine, this, args, false)
}

pub(super) fn find_index<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    find_from(machine, this, args, true)
}

fn reduce_from<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    reverse: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let callback = argument(args, 0);
    with_roots(machine, &[object, callback], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        require_callable(machine, callback)?;
        let mut indices: Box<dyn Iterator<Item = usize>> = if reverse {
            Box::new((0..length).rev())
        } else {
            Box::new(0..length)
        };
        let mut accumulator = args.get(1).copied();
        while accumulator.is_none() {
            let Some(index) = indices.next() else {
                return Err(type_error("Reduce of an empty array with no initial value"));
            };
            tick(machine)?;
            if has_index(machine, object, index)? {
                accumulator = Some(get_index(machine, object, index)?);
            }
        }
        let mut accumulator = accumulator.expect("the loop above found an initial value");
        for index in indices {
            tick(machine)?;
            machine.refresh_native_roots(depth, &[object, callback, accumulator]);
            if has_index(machine, object, index)? {
                let value = get_index(machine, object, index)?;
                let position = crate::number_value(index as f64);
                accumulator = machine.call_callback(
                    callback,
                    Value::UNDEFINED,
                    &[accumulator, value, position, object],
                )?;
            }
        }
        Ok(accumulator)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn reduce<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    reduce_from(machine, this, args, false)
}

pub(super) fn reduce_right<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    reduce_from(machine, this, args, true)
}

/// `SortCompare`. `undefined` sorts last without reaching the comparator.
fn sort_compare<H: Host>(
    machine: &mut Machine<'_, H>,
    comparator: Value,
    left: Value,
    right: Value,
) -> Result<Ordering, EvalFailure> {
    match (left == Value::UNDEFINED, right == Value::UNDEFINED) {
        (true, true) => return Ok(Ordering::Equal),
        (true, false) => return Ok(Ordering::Greater),
        (false, true) => return Ok(Ordering::Less),
        (false, false) => {}
    }
    if comparator != Value::UNDEFINED {
        let result = machine.call_value(comparator, Value::UNDEFINED, &[left, right])?;
        let order = value_number(machine.coerce_number_observable(result)?);
        return Ok(order.partial_cmp(&0.0).unwrap_or(Ordering::Equal));
    }
    let left = machine.coerce_string_observable(left)?;
    let right = machine.coerce_string_observable(right)?;
    Ok(left.as_units().cmp(right.as_units()))
}

/// A stable bottom-up merge sort. A user comparator can be inconsistent or throw,
/// which the standard library's sort does not tolerate.
fn merge_sort<H: Host>(
    machine: &mut Machine<'_, H>,
    mut items: Vec<Value>,
    comparator: Value,
) -> Result<Vec<Value>, EvalFailure> {
    let length = items.len();
    let mut width = 1;
    while width < length {
        let mut merged = Vec::with_capacity(length);
        for start in (0..length).step_by(width * 2) {
            let middle = (start + width).min(length);
            let end = (start + width * 2).min(length);
            let (mut left, mut right) = (start, middle);
            while left < middle && right < end {
                let order = sort_compare(machine, comparator, items[left], items[right])?;
                if order == Ordering::Greater {
                    merged.push(items[right]);
                    right += 1;
                } else {
                    merged.push(items[left]);
                    left += 1;
                }
            }
            merged.extend_from_slice(&items[left..middle]);
            merged.extend_from_slice(&items[right..end]);
        }
        items = merged;
        width *= 2;
    }
    Ok(items)
}

pub(super) fn sort<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let comparator = argument(args, 0);
    if comparator != Value::UNDEFINED && !machine.is_callable(comparator)? {
        return Err(type_error("Array sort comparator is not callable"));
    }
    let object = to_object(machine, this)?;
    with_roots(machine, &[object, comparator], |machine, depth| {
        if comparator == Value::UNDEFINED
            && let Some(length) = machine.array_len(object)?
            && let Some((slot, kind)) = packed_numeric_exact_kind(machine, object, length)
        {
            let sorted = packed_default_sorted_values(machine, slot, kind, length)?;
            machine.replace_element_vector(slot, sorted);
            return Ok(object);
        }
        let values = super::array::elements(machine, object)?;
        let length = values.len();
        let present: Vec<Value> = values
            .into_iter()
            .filter(|value| *value != Value::HOLE)
            .collect();
        for &value in &present {
            keep_root(machine, depth, value);
        }
        let count = present.len();
        let sorted = merge_sort(machine, present, comparator)?;
        if count == length
            && let Some((slot, _)) = packed_numeric_exact_kind(machine, object, length)
        {
            machine.replace_element_vector(slot, sorted);
            return Ok(object);
        }
        for (index, value) in sorted.into_iter().enumerate() {
            set_index(machine, object, index, value)?;
        }
        // An array holds these slots already, so its length is no claim that fuel
        // has to bound, and most of them are holes that cost nothing to move past.
        let is_array = machine.array_len(object)?.is_some();
        for index in count..length {
            if is_array {
                machine.check_cancel().map_err(EvalFailure::Runtime)?;
            } else {
                tick(machine)?;
            }
            delete_index(machine, object, index)?;
        }
        recompute_array_element_kind(machine, object);
        Ok(object)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn reverse<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        if let Some((slot, _)) = packed_numeric_exact_kind(machine, object, length) {
            machine
                .consume_fuel((length / 2) as u64)
                .map_err(EvalFailure::Runtime)?;
            if let HeapEntry::Array { elements, .. } = &mut machine.heap[slot] {
                elements.reverse();
            }
            return Ok(object);
        }
        for lower in 0..length / 2 {
            tick(machine)?;
            let upper = length - lower - 1;
            let lower_exists = has_index(machine, object, lower)?;
            let lower_value = if lower_exists {
                get_index(machine, object, lower)?
            } else {
                Value::UNDEFINED
            };
            keep_root(machine, depth, lower_value);
            let upper_exists = has_index(machine, object, upper)?;
            let upper_value = if upper_exists {
                get_index(machine, object, upper)?
            } else {
                Value::UNDEFINED
            };
            keep_root(machine, depth, upper_value);
            match (lower_exists, upper_exists) {
                (true, true) => {
                    set_index(machine, object, lower, upper_value)?;
                    set_index(machine, object, upper, lower_value)?;
                }
                (false, true) => {
                    set_index(machine, object, lower, upper_value)?;
                    delete_index(machine, object, upper)?;
                }
                (true, false) => {
                    delete_index(machine, object, lower)?;
                    set_index(machine, object, upper, lower_value)?;
                }
                (false, false) => {}
            }
            machine.native_roots[depth].truncate(1);
        }
        Ok(object)
    })
    .map(BuiltinOutcome::Value)
}

/// One array that `FlattenIntoArray` is part way through.
struct FlattenLevel {
    source: Value,
    length: usize,
    index: usize,
    remaining: Option<usize>,
}

/// `FlattenIntoArray` with an explicit stack, because the script controls how
/// deeply arrays nest. `remaining` is `None` for an infinite depth, and `mapper`
/// applies to the top level only.
fn flatten_into<H: Host>(
    machine: &mut Machine<'_, H>,
    target: Value,
    source: Value,
    length: usize,
    remaining: Option<usize>,
    mapper: Option<(Value, Value)>,
) -> Result<(), EvalFailure> {
    with_roots(machine, &[source], |machine, depth| {
        let mut levels = vec![FlattenLevel {
            source,
            length,
            index: 0,
            remaining,
        }];
        let mut to = 0;
        while let Some(level) = levels.last_mut() {
            tick(machine)?;
            if level.index >= level.length {
                levels.pop();
                machine.native_roots[depth].pop();
                continue;
            }
            let (source, index, remaining) = (level.source, level.index, level.remaining);
            level.index += 1;
            if !has_index(machine, source, index)? {
                continue;
            }
            let mut element = get_index(machine, source, index)?;
            if let Some((mapper, this_arg)) = mapper.filter(|_| levels.len() == 1) {
                let position = crate::number_value(index as f64);
                element = machine.call_value(mapper, this_arg, &[element, position, source])?;
            }
            if remaining != Some(0) && is_array(machine, element)? {
                if levels.len() > MAX_FLATTEN_DEPTH {
                    return Err(range_error("Array is nested too deeply to flatten"));
                }
                keep_root(machine, depth, element);
                let length = length_of_array_like(machine, element)?;
                levels.push(FlattenLevel {
                    source: element,
                    length,
                    index: 0,
                    remaining: remaining.map(|remaining| remaining - 1),
                });
            } else {
                if to >= MAX_SAFE_ARRAY_LENGTH {
                    return Err(type_error("Array length exceeds the safe integer limit"));
                }
                create_index(machine, target, to, element)?;
                to += 1;
            }
        }
        Ok(())
    })
}

pub(super) fn flat<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    with_roots(machine, &[object], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        let requested = match argument(args, 0) {
            Value::UNDEFINED => 1.0,
            requested => to_integer_or_infinity(machine, requested)?.max(0.0),
        };
        let remaining = requested.is_finite().then_some(requested as usize);
        let target = array_species_create(machine, object, 0)?;
        keep_root(machine, depth, target);
        flatten_into(machine, target, object, length, remaining, None)?;
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn flat_map<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let (mapper, this_arg) = (argument(args, 0), argument(args, 1));
    with_roots(machine, &[object, mapper, this_arg], |machine, depth| {
        let length = length_of_array_like(machine, object)?;
        require_callable(machine, mapper)?;
        let target = array_species_create(machine, object, 0)?;
        keep_root(machine, depth, target);
        flatten_into(
            machine,
            target,
            object,
            length,
            Some(1),
            Some((mapper, this_arg)),
        )?;
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

pub(super) fn fill<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let object = to_object(machine, this)?;
    let value = argument(args, 0);
    with_roots(machine, &[object, value], |machine, _| {
        let length = length_of_array_like(machine, object)?;
        let start = relative_position(machine, argument(args, 1), length)?;
        let end = match argument(args, 2) {
            Value::UNDEFINED => length,
            end => relative_position(machine, end, length)?,
        };
        let count = end.saturating_sub(start);
        if count > 0
            && let Some((slot, _)) = packed_numeric_kind(machine, object, end)
        {
            machine
                .consume_fuel(count as u64)
                .map_err(EvalFailure::Runtime)?;
            if let HeapEntry::Array { kind, elements, .. } = &mut machine.heap[slot] {
                elements[start..end].fill(value);
                *kind = if start == 0 && end == elements.len() {
                    ArrayElementKind::Int32.including(value)
                } else {
                    kind.including(value)
                };
            }
            return Ok(object);
        }
        for index in start..end {
            tick(machine)?;
            set_index(machine, object, index, value)?;
        }
        if start == 0 && end >= length {
            recompute_array_element_kind(machine, object);
        }
        Ok(object)
    })
    .map(BuiltinOutcome::Value)
}

/// `Array(...)`. A single Number argument is a length, which must be a valid one;
/// any other single argument is an element.
pub(super) fn constructor<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let new_target = machine.current_new_target();
    let default = machine.intrinsics.array_prototype;
    let prototype = if new_target == Value::UNDEFINED {
        default
    } else {
        let candidate = machine.get_named_property(new_target, "prototype")?;
        if machine.is_object(candidate) {
            candidate
        } else {
            default
        }
    };
    let array = match args {
        [length]
            if matches!(
                length.decode(),
                Some(Decoded::Int32(_) | Decoded::Number(_))
            ) =>
        {
            let length = value_number(*length);
            let integer = crate::to_uint32(length);
            if f64::from(integer) != length {
                return Err(range_error("Invalid array length"));
            }
            array_create(machine, integer as usize)?
        }
        _ => super::allocate_array(machine, args.to_vec())?,
    };
    if prototype != default {
        machine.set_prototype(array, prototype)?;
    }
    Ok(BuiltinOutcome::Value(array))
}

pub(super) fn is_array_method<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(Value::boolean(is_array(
        machine,
        argument(args, 0),
    )?)))
}

/// The receiver a static `Array` method builds into: `C` when it is a
/// constructor, and an intrinsic array otherwise.
fn construct_from_receiver<H: Host>(
    machine: &mut Machine<'_, H>,
    receiver: Value,
    length: Option<usize>,
) -> Result<Value, EvalFailure> {
    if machine.is_constructor(receiver)? {
        return match length {
            Some(length) => {
                machine.construct_value(receiver, &[crate::number_value(length as f64)])
            }
            None => machine.construct_value(receiver, &[]),
        };
    }
    array_create(machine, length.unwrap_or(0))
}

pub(super) fn of<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    with_roots(machine, args, |machine, depth| {
        let target = construct_from_receiver(machine, this, Some(args.len()))?;
        keep_root(machine, depth, target);
        for (index, &value) in args.iter().enumerate() {
            create_index(machine, target, index, value)?;
        }
        set_length(machine, target, args.len())?;
        recompute_array_element_kind(machine, target);
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

fn iterator_method<H: Host>(
    machine: &mut Machine<'_, H>,
    items: Value,
) -> Result<Option<Value>, EvalFailure> {
    let key = machine.property_key_from_value(machine.intrinsics.builtins.symbol_iterator())?;
    let method = machine.get_property_key(items, &key)?;
    if matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
        return Ok(None);
    }
    if !machine.is_callable(method)? {
        return Err(type_error("value is not iterable"));
    }
    Ok(Some(method))
}

fn close_and_fail<H: Host>(
    machine: &mut Machine<'_, H>,
    iterator: Value,
    failure: EvalFailure,
) -> EvalFailure {
    let (closed, _) = machine.close_iterator_raw(iterator);
    match closed {
        Err(EvalFailure::Runtime(kind)) => EvalFailure::Runtime(kind),
        _ => failure,
    }
}

pub(super) fn from<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let (items, mapper, this_arg) = (argument(args, 0), argument(args, 1), argument(args, 2));
    if mapper != Value::UNDEFINED && !machine.is_callable(mapper)? {
        return Err(type_error("Array.from mapper is not callable"));
    }
    with_roots(machine, &[items, mapper, this_arg], |machine, depth| {
        if let Some(method) = iterator_method(machine, items)? {
            let target = construct_from_receiver(machine, this, None)?;
            keep_root(machine, depth, target);
            let opened = machine.call_value(method, items, &[])?;
            if !machine.is_object(opened) {
                return Err(type_error("iterator method returned a non-object"));
            }
            let next = machine.get_named_property(opened, "next")?;
            let iterator = machine.create_protocol_iterator(opened, next)?;
            keep_root(machine, depth, iterator);
            let mut index = 0;
            loop {
                let (done, value) = machine.iterator_next(iterator)?;
                if done {
                    set_length(machine, target, index)?;
                    return Ok(target);
                }
                let mapped = if mapper == Value::UNDEFINED {
                    value
                } else {
                    let position = crate::number_value(index as f64);
                    match machine.call_value(mapper, this_arg, &[value, position]) {
                        Ok(mapped) => mapped,
                        Err(failure) => return Err(close_and_fail(machine, iterator, failure)),
                    }
                };
                if let Err(failure) = create_index(machine, target, index, mapped) {
                    return Err(close_and_fail(machine, iterator, failure));
                }
                index += 1;
            }
        }
        let source = to_object(machine, items)?;
        keep_root(machine, depth, source);
        let length = length_of_array_like(machine, source)?;
        let target = construct_from_receiver(machine, this, Some(length))?;
        keep_root(machine, depth, target);
        for index in 0..length {
            tick(machine)?;
            let value = get_index(machine, source, index)?;
            let mapped = if mapper == Value::UNDEFINED {
                value
            } else {
                let position = crate::number_value(index as f64);
                machine.call_value(mapper, this_arg, &[value, position])?
            };
            create_index(machine, target, index, mapped)?;
        }
        set_length(machine, target, length)?;
        recompute_array_element_kind(machine, target);
        Ok(target)
    })
    .map(BuiltinOutcome::Value)
}

mod from_async;
mod packed;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_part2;

use packed::{
    PACKED_SCAN_CHUNK, packed_default_sorted_values, packed_includes, packed_index_of,
    packed_last_index_of, packed_numeric_exact_kind, packed_numeric_kind,
    plain_writable_target_slot, property_map_is_empty, push_int32_ascii,
    recompute_array_element_kind,
};
