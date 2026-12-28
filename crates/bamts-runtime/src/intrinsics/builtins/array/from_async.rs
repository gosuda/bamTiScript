use super::*;

pub(super) fn install_from_async<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    array_prototype: Value,
    array_constructor: Value,
) {
    let from_async = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "fromAsync",
            length: 3,
            handler: from_async::<H>,
        },
    );
    define_from_async_static(
        heap,
        atoms,
        shapes,
        array_constructor,
        "fromAsync",
        from_async,
    );
    let mut targets = Vec::new();
    for (name, handler) in [
        (
            "Array.fromAsync result",
            iter_result::<H> as BuiltinHandler<H>,
        ),
        ("Array.fromAsync reject cap", reject_cap_handler::<H>),
        ("Array.fromAsync mapped", iter_mapped::<H>),
        ("Array.fromAsync mapped rejected", iter_mapped_rejected::<H>),
        ("Array.fromAsync array-like value", arraylike_value::<H>),
        ("Array.fromAsync close settled", close_settled::<H>),
        ("Array.fromAsync array-like mapped", arraylike_mapped::<H>),
    ] {
        targets.push(install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length: 1,
                handler,
            },
        ));
    }
    let target_table = crate::intrinsics::push(
        heap,
        HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&targets),
            elements: targets,
            properties: crate::PropertyMap::default(),
            prototype: None,
            extensible: true,
            length_writable: true,
        },
    );
    define_data(
        heap,
        atoms,
        shapes,
        array_prototype,
        TARGETS_PROPERTY,
        target_table,
    );
}

// ---- Array.fromAsync ---------------------------------------------------------

/// Hidden property on `%Array.prototype%` holding the continuation targets for
/// the native `Array.fromAsync` reaction chains. Engine records only; the NUL
/// prefix keeps it out of the user-visible namespace.
const TARGETS_PROPERTY: &str = "\0array.fromAsync.targets";
const T_ITER_RESULT: usize = 0;
const T_REJECT_CAP: usize = 1;
const T_ITER_MAPPED: usize = 2;
const T_ITER_MAPPED_REJECTED: usize = 3;
const T_ARRAYLIKE_VALUE: usize = 4;
const T_CLOSE_SETTLED: usize = 5;
const T_ARRAYLIKE_MAPPED: usize = 6;

/// `this` on a call-by-name builtin cannot receive the task's record object,
/// so every `Array.fromAsync` continuation state lives on an ordinary object
/// behind NUL-prefixed own properties.
const FIELD_MODE: &str = "\0mode";
const FIELD_ITER: &str = "\0iter";
const FIELD_SOURCE: &str = "\0source";
const FIELD_ARRAY: &str = "\0array";
const FIELD_MAPPER: &str = "\0mapper";
const FIELD_THIS_ARG: &str = "\0thisArg";
const FIELD_K: &str = "\0k";
const FIELD_LEN: &str = "\0len";
const FIELD_PENDING: &str = "\0pendingReason";
const FIELD_CAP: &str = "\0cap";

/// Mirrors `array.rs`'s static-property writer: a static on the Array
/// constructor lives in a `NativeFunction` entry, which `define_data` does
/// not accept.
fn define_from_async_static(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    constructor: Value,
    name: &str,
    value: Value,
) {
    let HeapEntry::NativeFunction { properties, .. } =
        &mut heap[super::super::heap_index(constructor)]
    else {
        panic!("Array fromAsync attaches to a native-function constructor")
    };
    properties.insert(
        shapes,
        PropertyKey::Named(atoms.intern_str(name)),
        super::super::builtin_property(value),
    );
}

fn target<H: Host>(machine: &mut Machine<'_, H>, index: usize) -> Result<Value, EvalFailure> {
    let prototype = machine.intrinsics.builtins.array_prototype();
    let table = machine.get_named_property(prototype, TARGETS_PROPERTY)?;
    Ok(machine
        .array_elements(table)?
        .expect("fromAsync continuation table is an array")[index])
}

fn bound_target<H: Host>(
    machine: &mut Machine<'_, H>,
    index: usize,
    record: Value,
) -> Result<Value, EvalFailure> {
    let target = target(machine, index)?;
    machine.create_promise_resolver_function(target, record)
}

fn attach<H: Host>(
    machine: &mut Machine<'_, H>,
    promise: Value,
    on_fulfilled: usize,
    on_rejected: usize,
    record: Value,
) -> Result<(), EvalFailure> {
    let fulfilled = bound_target(machine, on_fulfilled, record)?;
    let rejected = bound_target(machine, on_rejected, record)?;
    machine.promise_then(promise, fulfilled, rejected)?;
    Ok(())
}

/// GetMethod: nullish reads return `None`; non-callable non-nullish reads are
/// a TypeError.
fn get_method<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
    key: &PropertyKey,
) -> Result<Option<Value>, EvalFailure> {
    let method = machine.get_property_key(value, key)?;
    match method.decode() {
        Some(Decoded::Undefined | Decoded::Null) | None => Ok(None),
        _ if machine.is_callable(method)? => Ok(Some(method)),
        _ => Err(type_error(
            "Array.fromAsync iterator method is not callable",
        )),
    }
}

fn get_iterator_from_method<H: Host>(
    machine: &mut Machine<'_, H>,
    items: Value,
    method: Value,
    from_sync: bool,
) -> Result<Value, EvalFailure> {
    let iterator = machine.call_value(method, items, &[])?;
    if !machine.is_object(iterator) {
        return Err(type_error("Array.fromAsync iterator is not an object"));
    }
    let next = machine.get_named_property(iterator, "next")?;
    if from_sync {
        machine.create_async_from_sync_iterator(iterator, next)
    } else {
        machine.create_protocol_iterator(iterator, next)
    }
}

fn new_record<H: Host>(machine: &mut Machine<'_, H>) -> Result<Value, EvalFailure> {
    machine
        .allocate(HeapEntry::Object {
            properties: crate::PropertyMap::default(),
            prototype: Some(machine.intrinsics.object_prototype),
            extensible: true,
            boxed_primitive: None,
        })
        .map_err(EvalFailure::Runtime)
}

fn record_put<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    field: &'static str,
    value: Value,
) -> Result<(), EvalFailure> {
    machine.set_data_property(record, field, value)
}

fn record_get<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    field: &'static str,
) -> Result<Value, EvalFailure> {
    machine.get_named_property(record, field)
}

fn record_number<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    field: &'static str,
) -> Result<f64, EvalFailure> {
    Ok(value_number(record_get(machine, record, field)?))
}

fn record_bump_k<H: Host>(machine: &mut Machine<'_, H>, record: Value) -> Result<(), EvalFailure> {
    let k = record_number(machine, record, FIELD_K)?;
    record_put(machine, record, FIELD_K, crate::number_value(k + 1.0))
}

fn resolve_cap<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    value: Value,
) -> Result<(), EvalFailure> {
    let cap = record_get(machine, record, FIELD_CAP)?;
    machine.resolve_promise_resolver(cap, value)
}

fn reject_cap_value<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    reason: Value,
) -> Result<(), EvalFailure> {
    let cap = record_get(machine, record, FIELD_CAP)?;
    machine.reject_promise_resolver(cap, reason)
}

fn reject_cap_failure<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    failure: EvalFailure,
) -> Result<(), EvalFailure> {
    let cap = record_get(machine, record, FIELD_CAP)?;
    machine.reject_promise_resolver_failure(cap, failure)
}

/// EvalFailure of a JS-visible throw is materialized as the exact Value a
/// rejection must carry: route it through a throwaway capability whose settled
/// state stores the engine-generated reason.
fn failure_reason_value<H: Host>(
    machine: &mut Machine<'_, H>,
    failure: EvalFailure,
) -> Result<Value, EvalFailure> {
    let probe = machine.create_promise()?;
    let probe_record = machine.create_promise_resolver(probe)?;
    machine.reject_promise_resolver_failure(probe_record, failure)?;
    let index = machine
        .runtime_slot(probe)
        .map_err(EvalFailure::Runtime)?
        .expect("throwaway promise is a heap object");
    let HeapEntry::Promise {
        state: crate::PromiseState::Rejected { reason, .. },
        ..
    } = &machine.heap[index]
    else {
        panic!("a freshly rejected promise holds its reason")
    };
    Ok(*reason)
}

fn close_then_reject<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    failure: EvalFailure,
) -> Result<(), EvalFailure> {
    let reason = failure_reason_value(machine, failure)?;
    record_put(machine, record, FIELD_PENDING, reason)?;
    start_async_close(machine, record)
}

/// AsyncIteratorClose over the loop's throw completion: notify `return`,
/// await its result, then rethrow the original completion in both schedules.
fn start_async_close<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
) -> Result<(), EvalFailure> {
    let iterator = record_get(machine, record, FIELD_ITER)?;
    let reason = record_get(machine, record, FIELD_PENDING)?;
    let (result, had_close) = machine.close_iterator_raw(iterator);
    match result {
        Err(_) => reject_cap_value(machine, record, reason),
        Ok(value) if had_close => {
            let settled = machine.promise_resolve(value)?;
            attach(machine, settled, T_CLOSE_SETTLED, T_CLOSE_SETTLED, record)
        }
        Ok(_) => reject_cap_value(machine, record, reason),
    }
}

fn iter_driver<H: Host>(machine: &mut Machine<'_, H>, record: Value) -> Result<(), EvalFailure> {
    let k = record_number(machine, record, FIELD_K)?;
    if k >= MAX_SAFE_INTEGER {
        return close_then_reject(
            machine,
            record,
            type_error("Array.fromAsync length exceeds safe integer range"),
        );
    }
    let iterator = record_get(machine, record, FIELD_ITER)?;
    let stepped = machine.iterator_step(iterator);
    match stepped {
        Err(EvalFailure::Runtime(kind)) => Err(EvalFailure::Runtime(kind)),
        Err(failure) => reject_cap_failure(machine, record, failure),
        Ok(raw) => {
            // Await(nextResult): async-from-sync stepping already returns the
            // spec continuation promise; protocol iterators resolve whatever
            // `next` returned.
            let awaited = machine.promise_resolve(raw)?;
            attach(machine, awaited, T_ITER_RESULT, T_REJECT_CAP, record)
        }
    }
}

fn define_element<H: Host>(
    machine: &mut Machine<'_, H>,
    array: Value,
    k: f64,
    value: Value,
) -> Result<(), EvalFailure> {
    create_data_property(machine, array, k as usize, value)
}

fn define_then_continue<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    value: Value,
) -> Result<(), EvalFailure> {
    let k = record_number(machine, record, FIELD_K)?;
    let array = record_get(machine, record, FIELD_ARRAY)?;
    match define_element(machine, array, k, value) {
        Err(EvalFailure::Runtime(kind)) => Err(EvalFailure::Runtime(kind)),
        Err(failure) => close_then_reject(machine, record, failure),
        Ok(()) => {
            record_bump_k(machine, record)?;
            iter_driver(machine, record)
        }
    }
}

fn iter_result<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let result = argument(args, 1);
    if !machine.is_object(result) {
        reject_cap_failure(
            machine,
            record,
            type_error("Array.fromAsync iterator result is not an object"),
        )?;
        return Ok(BuiltinOutcome::Value(Value::UNDEFINED));
    }
    let k = record_number(machine, record, FIELD_K)?;
    let array = record_get(machine, record, FIELD_ARRAY)?;
    match machine.get_named_property(result, "done") {
        Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
        Err(failure) => return reject_cap_failure_and_void(machine, record, failure),
        Ok(done) if machine.to_boolean(done) => {
            // Set(array, "length", F(k), true) then return array.
            match machine.set_data_property(array, "length", crate::number_value(k)) {
                Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
                Err(failure) => return reject_cap_failure_and_void(machine, record, failure),
                Ok(()) => {
                    resolve_cap(machine, record, array)?;
                    return Ok(BuiltinOutcome::Value(Value::UNDEFINED));
                }
            }
        }
        Ok(_) => {}
    }
    let value = match machine.get_named_property(result, "value") {
        Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
        Err(failure) => return reject_cap_failure_and_void(machine, record, failure),
        Ok(value) => value,
    };
    let mapper = record_get(machine, record, FIELD_MAPPER)?;
    if mapper == Value::UNDEFINED {
        define_then_continue(machine, record, value)?;
        return Ok(BuiltinOutcome::Value(Value::UNDEFINED));
    }
    let this_arg = record_get(machine, record, FIELD_THIS_ARG)?;
    match machine.call_value(mapper, this_arg, &[value, crate::number_value(k)]) {
        Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
        Err(failure) => {
            close_then_reject(machine, record, failure)?;
        }
        Ok(called) => {
            // IfAbruptCloseAsyncIterator(Await(mappedValue)): a mapped
            // rejection closes the iterator with the rejection reason.
            let awaited = machine.promise_resolve(called)?;
            attach(
                machine,
                awaited,
                T_ITER_MAPPED,
                T_ITER_MAPPED_REJECTED,
                record,
            )?;
        }
    }
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn iter_mapped<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let mapped = argument(args, 1);
    define_then_continue(machine, record, mapped)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn iter_mapped_rejected<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let reason = argument(args, 1);
    record_put(machine, record, FIELD_PENDING, reason)?;
    start_async_close(machine, record)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn reject_cap_handler<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    reject_cap_value(machine, argument(args, 0), argument(args, 1))?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn close_settled<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let reason = record_get(machine, record, FIELD_PENDING)?;
    reject_cap_value(machine, record, reason)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn arraylike_driver<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
) -> Result<(), EvalFailure> {
    let k = record_number(machine, record, FIELD_K)?;
    let length = record_number(machine, record, FIELD_LEN)?;
    if k >= length {
        let array = record_get(machine, record, FIELD_ARRAY)?;
        machine.set_data_property(array, "length", crate::number_value(length))?;
        recompute_array_element_kind(machine, array);
        return resolve_cap(machine, record, array);
    }
    let source = record_get(machine, record, FIELD_SOURCE)?;
    let key = index_key(&mut machine.atoms, k as usize);
    match machine.get_property_key(source, &key) {
        Err(EvalFailure::Runtime(kind)) => Err(EvalFailure::Runtime(kind)),
        Err(failure) => reject_cap_failure(machine, record, failure),
        Ok(value) => {
            let awaited = machine.promise_resolve(value)?;
            attach(machine, awaited, T_ARRAYLIKE_VALUE, T_REJECT_CAP, record)
        }
    }
}

fn arraylike_value<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let value = argument(args, 1);
    let mapper = record_get(machine, record, FIELD_MAPPER)?;
    if mapper == Value::UNDEFINED {
        let k = record_number(machine, record, FIELD_K)?;
        let array = record_get(machine, record, FIELD_ARRAY)?;
        define_element(machine, array, k, value)?;
        record_bump_k(machine, record)?;
        arraylike_driver(machine, record)?;
        return Ok(BuiltinOutcome::Value(Value::UNDEFINED));
    }
    let k = record_number(machine, record, FIELD_K)?;
    let this_arg = record_get(machine, record, FIELD_THIS_ARG)?;
    let called = machine.call_value(mapper, this_arg, &[value, crate::number_value(k)])?;
    let awaited = machine.promise_resolve(called)?;
    attach(machine, awaited, T_ARRAYLIKE_MAPPED, T_REJECT_CAP, record)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn arraylike_mapped<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let record = argument(args, 0);
    let mapped = argument(args, 1);
    let k = record_number(machine, record, FIELD_K)?;
    let array = record_get(machine, record, FIELD_ARRAY)?;
    define_element(machine, array, k, mapped)?;
    record_bump_k(machine, record)?;
    arraylike_driver(machine, record)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn reject_cap_failure_and_void<H: Host>(
    machine: &mut Machine<'_, H>,
    record: Value,
    failure: EvalFailure,
) -> Result<BuiltinOutcome, EvalFailure> {
    reject_cap_failure(machine, record, failure)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn from_async_run<H: Host>(
    machine: &mut Machine<'_, H>,
    ctor: Value,
    args: &[Value],
    cap: Value,
) -> Result<(), EvalFailure> {
    let items = argument(args, 0);
    let mapper = argument(args, 1);
    if mapper != Value::UNDEFINED && !machine.is_callable(mapper)? {
        return Err(type_error("Array.fromAsync mapper is not callable"));
    }
    let this_arg = argument(args, 2);
    let async_key =
        machine.property_key_from_value(machine.intrinsics.builtins.symbol_async_iterator())?;
    let mut iterator_handle = None;
    if let Some(method) = get_method(machine, items, &async_key)? {
        iterator_handle = Some(get_iterator_from_method(machine, items, method, false)?);
    } else {
        let sync_key =
            machine.property_key_from_value(machine.intrinsics.builtins.symbol_iterator())?;
        if let Some(method) = get_method(machine, items, &sync_key)? {
            iterator_handle = Some(get_iterator_from_method(machine, items, method, true)?);
        }
    }
    let record = new_record(machine)?;
    record_put(machine, record, FIELD_CAP, cap)?;
    record_put(machine, record, FIELD_MAPPER, mapper)?;
    record_put(machine, record, FIELD_THIS_ARG, this_arg)?;
    record_put(machine, record, FIELD_K, crate::number_value(0.0))?;
    let construct = machine.is_constructor(ctor)?;
    if let Some(handle) = iterator_handle {
        // Construct(ctor) comes after GetIteratorFromMethod per 23.1.2.2.
        let array = if construct {
            machine.construct_value(ctor, &[])?
        } else {
            allocate_array(machine, Vec::new())?
        };
        record_put(machine, record, FIELD_MODE, Value::int32(0))?;
        record_put(machine, record, FIELD_ITER, handle)?;
        record_put(machine, record, FIELD_ARRAY, array)?;
        iter_driver(machine, record)
    } else {
        let array_like = machine.value_to_object(items)?;
        let length = length_of_array_like(machine, array_like)?;
        let array = if construct {
            machine.construct_value(ctor, &[crate::number_value(length as f64)])?
        } else {
            array_create(machine, length)?
        };
        record_put(machine, record, FIELD_MODE, Value::int32(1))?;
        record_put(machine, record, FIELD_SOURCE, array_like)?;
        record_put(
            machine,
            record,
            FIELD_LEN,
            crate::number_value(length as f64),
        )?;
        record_put(machine, record, FIELD_ARRAY, array)?;
        arraylike_driver(machine, record)
    }
}

fn from_async<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let promise = machine.create_promise()?;
    let cap = machine.create_promise_resolver(promise)?;
    match from_async_run(machine, this, args, cap) {
        Err(EvalFailure::Runtime(kind)) => Err(EvalFailure::Runtime(kind)),
        Err(failure) => {
            machine.reject_promise_resolver_failure(cap, failure)?;
            Ok(BuiltinOutcome::Value(promise))
        }
        Ok(()) => Ok(BuiltinOutcome::Value(promise)),
    }
}
