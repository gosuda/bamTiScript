use super::{BuiltinDef, BuiltinOutcome, BuiltinTable, native_function, push};
use crate::GetOutcome;
use crate::heap::Heap;
use crate::{
    ArrayElementKind, EvalFailure, HeapEntry, Host, Machine, Property, PropertyKey, PropertyMap,
    ShapeTable, ThrowOrigin,
};
use bamts_bytecode::{DescriptorSlot, EcmaString};
use bamts_native::{Decoded, Value};
use std::collections::BTreeMap;
mod array;
pub(crate) use array::is_array;
pub(crate) mod bigint;
mod collections;
mod date;
mod function_constructor;
mod intl;
pub(crate) mod iterator_helpers;
mod json;
mod number;
mod object;
mod object_statics;
mod promise;
pub(crate) mod property_descriptor;
pub(crate) mod proxy;
pub(crate) mod reflect;
mod regexp;
pub(crate) use regexp::initial_regexp_properties;
mod annex_b;
pub(crate) mod arraybuffer;
pub(crate) mod atomics;
pub(crate) mod dataview;
mod disposable_stack;
mod error;
pub(crate) use error::initialize_error;
mod math;
mod number_format;
pub(crate) use number_format::string_to_number;
pub(crate) mod regexp_v;
mod set_methods;
mod string;
mod structured_clone;
mod symbol;
mod temporal;
#[cfg(test)]
pub(crate) mod test_support;
mod timers;
pub(crate) mod typedarray;
mod uri;
pub(crate) mod weakref_finalization;
pub(crate) use collections::ordinary_runtime;
pub(crate) struct InstallOptions {
    pub(crate) timers_available: bool,
    pub(crate) script_compiler: bool,
}
pub(crate) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
    options: InstallOptions,
) {
    object::install_function_prototype(heap, atoms, shapes, builtins);
    symbol::install(heap, atoms, shapes, globals, builtins);
    let bigint_prototype = bigint::install(heap, atoms, shapes, globals, builtins);
    builtins.set_bigint_prototype(bigint_prototype);
    promise::install(heap, atoms, shapes, globals, builtins);
    if options.timers_available {
        timers::install(heap, atoms, shapes, globals, builtins);
    }
    collections::install_iterator_prototype(heap, atoms, shapes, builtins);
    iterator_helpers::install(heap, atoms, shapes, globals, builtins);
    collections::install_async_iterator_prototype(heap, atoms, shapes, builtins);
    collections::install_generator_prototype(heap, atoms, shapes, builtins);
    collections::install_async_generator_prototype(heap, atoms, shapes, builtins);
    collections::install(heap, atoms, shapes, globals, builtins);
    function_constructor::install(
        heap,
        atoms,
        shapes,
        globals,
        builtins,
        options.script_compiler,
    );
    collections::install_collection_edge(heap, atoms, shapes, globals, builtins);
    date::install(heap, atoms, shapes, globals, builtins);
    object::install(heap, atoms, shapes, globals, builtins);
    array::install(heap, atoms, shapes, globals, builtins);
    string::install(heap, atoms, shapes, globals, builtins);
    number::install(heap, atoms, shapes, globals, builtins);
    install_boolean(heap, atoms, shapes, globals, builtins);
    install_math(heap, atoms, shapes, globals, builtins);
    regexp::install(heap, atoms, shapes, globals, builtins);
    annex_b::install(heap, atoms, shapes, globals, builtins);
    weakref_finalization::install(heap, atoms, shapes, globals, builtins);
    arraybuffer::install(heap, atoms, shapes, globals, builtins);
    atomics::install(heap, atoms, shapes, globals, builtins);
    typedarray::install(heap, atoms, shapes, globals, builtins);
    dataview::install(heap, atoms, shapes, globals, builtins);
    install_globals(heap, atoms, shapes, globals, builtins);
    json::install(heap, atoms, shapes, globals, builtins);
    install_errors(heap, atoms, shapes, globals, builtins);
    error::install(heap, atoms, shapes, globals, builtins);
    proxy::install(heap, atoms, shapes, globals, builtins);
    if let Some(id) = builtins.id_named("Proxy") {
        builtins.set_constructable(id, true);
    }
    reflect::install(heap, atoms, shapes, globals, builtins);
    uri::install(heap, atoms, shapes, globals, builtins);
    disposable_stack::install(heap, atoms, shapes, globals, builtins);
    temporal::install(heap, atoms, shapes, globals, builtins);
    intl::install(heap, atoms, shapes, globals, builtins);
}
/// Runs `body` with `roots` kept alive across any user code it reaches. The
/// frame's depth is passed in, so `keep_root` can add values found along the way.
fn with_roots<H: Host, T>(
    machine: &mut Machine<'_, H>,
    roots: &[Value],
    body: impl FnOnce(&mut Machine<'_, H>, usize) -> Result<T, EvalFailure>,
) -> Result<T, EvalFailure> {
    let depth = machine.native_roots.len();
    machine.push_native_roots(depth, roots);
    let result = body(machine, depth);
    machine.pop_native_roots(depth);
    result
}
fn keep_root<H: Host>(machine: &mut Machine<'_, H>, depth: usize, value: Value) {
    machine.native_roots[depth].push(value);
}
/// How many roots the frame at `depth` holds, for `release_roots`.
fn root_count<H: Host>(machine: &Machine<'_, H>, depth: usize) -> usize {
    machine.native_roots[depth].len()
}
/// Drops the roots that `keep_root` added after the frame held `count`. A loop that
/// is done with the values of a step calls this, so that it holds one step at a time.
fn release_roots<H: Host>(machine: &mut Machine<'_, H>, depth: usize, count: usize) {
    machine.native_roots[depth].truncate(count);
}
fn install_function<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    definition: BuiltinDef<H>,
) -> Value {
    let id = builtins.register(definition);
    let installed = builtins.get(id);
    native_function(heap, atoms, shapes, id, installed.name, installed.length)
}

/// Installs a builtin **constructor** (`[[Construct]]` present). Method,
/// static, and accessor installs keep using `install_function`, which
/// registers non-constructable by default.
pub(crate) fn install_constructor_function<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    definition: BuiltinDef<H>,
) -> Value {
    let id = builtins.register_constructor(definition);
    let installed = builtins.get(id);
    native_function(heap, atoms, shapes, id, installed.name, installed.length)
}
pub(crate) fn define_data(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: &str,
    value: Value,
) {
    let index = heap_index(object);
    match &mut heap[index] {
        HeapEntry::Object { properties, .. }
        | HeapEntry::Array { properties, .. }
        | HeapEntry::Function { properties, .. }
        | HeapEntry::Script { properties, .. }
        | HeapEntry::NativeFunction { properties, .. }
        | HeapEntry::RegExp { properties, .. }
        | HeapEntry::Date { properties, .. }
        | HeapEntry::Temporal { properties, .. }
        | HeapEntry::Intl { properties, .. } => {
            properties.insert(
                shapes,
                PropertyKey::Named(atoms.intern_str(name)),
                builtin_property(value),
            );
        }
        _ => panic!("intrinsic property target must be an ordinary object"),
    }
}
/// Installs a symbol-keyed property on an intrinsic object of any shape.
pub(crate) fn define_symbol_property(
    heap: &mut Heap,
    shapes: &mut crate::ShapeTable,
    object: Value,
    symbol: Value,
    property: Property,
) {
    let key = PropertyKey::Symbol(heap_index(symbol) as u32);
    let index = heap_index(object);
    match &mut heap[index] {
        HeapEntry::Object { properties, .. }
        | HeapEntry::Array { properties, .. }
        | HeapEntry::Function { properties, .. }
        | HeapEntry::NativeFunction { properties, .. }
        | HeapEntry::RegExp { properties, .. }
        | HeapEntry::Date { properties, .. } => {
            properties.insert(shapes, key, property);
        }
        _ => panic!("intrinsic property target must be an ordinary object"),
    }
}
pub(super) fn define_to_string_tag(
    heap: &mut Heap,
    shapes: &mut crate::ShapeTable,
    object: Value,
    symbol: Value,
    tag: &str,
) {
    let value = push(heap, HeapEntry::String(EcmaString::encode(tag)));
    let index = heap_index(object);
    let HeapEntry::Object { properties, .. } = &mut heap[index] else {
        panic!("namespace tag target must be an ordinary object");
    };
    properties.insert(
        shapes,
        PropertyKey::Symbol(heap_index(symbol) as u32),
        Property::Data {
            value,
            writable: false,
            enumerable: false,
            configurable: true,
        },
    );
}
/// Installs a named data property that is non-writable, non-enumerable, and
/// non-configurable onto an ordinary object, array, or native function.
pub(crate) fn define_frozen_data(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: &str,
    value: Value,
) {
    let index = heap_index(object);
    let properties = match &mut heap[index] {
        HeapEntry::Object { properties, .. }
        | HeapEntry::Array { properties, .. }
        | HeapEntry::Function { properties, .. }
        | HeapEntry::Script { properties, .. }
        | HeapEntry::RegExp { properties, .. }
        | HeapEntry::NativeFunction { properties, .. } => properties,
        _ => panic!("frozen property target must be an ordinary object"),
    };
    properties.insert(
        shapes,
        PropertyKey::Named(atoms.intern_str(name)),
        Property::Data {
            value,
            writable: false,
            enumerable: false,
            configurable: false,
        },
    );
}
fn builtin_property(value: Value) -> Property {
    Property::Data {
        value,
        writable: true,
        enumerable: false,
        configurable: true,
    }
}
fn heap_index(value: Value) -> usize {
    let bamts_native::Decoded::HeapRef(id) = value.decode().expect("intrinsic value is valid")
    else {
        panic!("intrinsic value is a heap reference");
    };
    id.slot() as usize - 1
}
fn allocate_string<H: Host>(
    machine: &mut Machine<'_, H>,
    text: EcmaString,
) -> Result<Value, EvalFailure> {
    machine
        .allocate(HeapEntry::String(text))
        .map_err(EvalFailure::Runtime)
}
fn allocate_array<H: Host>(
    machine: &mut Machine<'_, H>,
    elements: Vec<Value>,
) -> Result<Value, EvalFailure> {
    machine
        .allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&elements),
            elements,
            properties: PropertyMap::default(),
            prototype: Some(machine.intrinsics.array_prototype),
            extensible: true,
            length_writable: true,
        })
        .map_err(EvalFailure::Runtime)
}
fn value_number(value: Value) -> f64 {
    match value.decode() {
        Some(bamts_native::Decoded::Int32(value)) => f64::from(value as i32),
        Some(bamts_native::Decoded::Number(value)) => value,
        _ => f64::NAN,
    }
}

pub(super) fn argument(args: &[Value], index: usize) -> Value {
    args.get(index).copied().unwrap_or(Value::UNDEFINED)
}

pub(super) fn number<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<f64, EvalFailure> {
    machine.coerce_number_observable(value).map(value_number)
}

const MAX_SAFE_INTEGER: f64 = 9_007_199_254_740_991.0;

pub(super) fn length_of_array_like<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
) -> Result<usize, EvalFailure> {
    let length = machine.get_named_property(object, "length")?;
    let length = value_number(machine.coerce_number_observable(length)?);
    if length.is_nan() || length <= 0.0 {
        return Ok(0);
    }
    if length == f64::INFINITY {
        return Ok(MAX_SAFE_INTEGER as usize);
    }
    Ok(length.trunc().min(MAX_SAFE_INTEGER) as usize)
}

#[allow(dead_code)]
pub(crate) fn to_uint8<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<u8, EvalFailure> {
    let number = match machine.coerce_number_observable(value)?.decode() {
        Some(Decoded::Int32(value)) => f64::from(value as i32),
        Some(Decoded::Number(value)) => value,
        _ => unreachable!("ToNumber produces a numeric value"),
    };
    Ok(to_uint8_from_f64(number))
}

/// ECMA-262 §7.1.11 ToUint8: NaN, ±0, and ±∞ all yield 0; every other finite
/// Number is truncated toward zero and reduced modulo 256 into `[0, 256)`.
/// `rem_euclid` returns a non-negative remainder strictly less than 256 for
/// finite input, so the narrowing cast never saturates (unlike `as i64 as u8`,
/// which saturates out-of-i64 finite values such as `1e20` to 255).
#[allow(dead_code)]
fn to_uint8_from_f64(number: f64) -> u8 {
    if number.is_finite() && number != 0.0 {
        number.trunc().rem_euclid(256.0) as u8
    } else {
        0
    }
}

/// `GetPrototypeFromConstructor` for the running built-in constructor.
fn prototype_from_new_target<H: Host>(
    machine: &mut Machine<'_, H>,
    default_prototype: Value,
) -> Result<Value, EvalFailure> {
    let new_target = machine.current_new_target();
    if new_target == Value::UNDEFINED {
        return Ok(default_prototype);
    }
    let prototype = machine.get_named_property(new_target, "prototype")?;
    Ok(if machine.is_object(prototype) {
        prototype
    } else {
        default_prototype
    })
}
/// The wrapper object a primitive-wrapping constructor returns.
fn wrap_for_new_target<H: Host>(
    machine: &mut Machine<'_, H>,
    primitive: Value,
    default_prototype: Value,
) -> Result<BuiltinOutcome, EvalFailure> {
    let prototype = with_roots(machine, &[primitive], |machine, _| {
        prototype_from_new_target(machine, default_prototype)
    })?;
    let wrapper = machine.box_primitive(primitive)?;
    if let HeapEntry::Object {
        prototype: slot, ..
    } = &mut machine.heap[heap_index(wrapper)]
    {
        *slot = Some(prototype);
    }
    Ok(BuiltinOutcome::Value(wrapper))
}
fn to_integer_or_infinity<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<f64, EvalFailure> {
    let number = value_number(machine.coerce_number_observable(value)?);
    Ok(if number.is_nan() || number == 0.0 {
        0.0
    } else {
        number.trunc()
    })
}
fn type_error(operation: &'static str) -> EvalFailure {
    EvalFailure::Throw(ThrowOrigin::TypeError { operation })
}
fn range_error(operation: &'static str) -> EvalFailure {
    EvalFailure::Throw(ThrowOrigin::RangeError { operation })
}
fn uri_error(operation: &'static str) -> EvalFailure {
    EvalFailure::Throw(ThrowOrigin::UriError { operation })
}
fn define_array_length(
    kind: &mut crate::ArrayElementKind,
    elements: &mut Vec<Value>,
    properties: &mut PropertyMap,
    atoms: &crate::AtomTable,
    length_writable: bool,
    shapes: &crate::ShapeTable,
    length: usize,
) -> Result<(), EvalFailure> {
    if !length_writable && length != elements.len() {
        return Err(type_error("Cannot redefine non-writable array length"));
    }
    if crate::apply_array_length(kind, elements, properties, atoms, length, shapes) {
        Ok(())
    } else {
        Err(type_error("define array length"))
    }
}
fn install_boolean<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let prototype = builtins.boolean_prototype();
    let constructor = install_constructor_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "Boolean",
            length: 1,
            handler: boolean_constructor::<H>,
        },
    );
    builtins.set_constructor_prototype(heap, atoms, shapes, constructor, prototype);
    globals.insert(EcmaString::encode("Boolean"), constructor);
    let value_of = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "valueOf",
            length: 0,
            handler: boolean_value_of::<H>,
        },
    );
    define_data(heap, atoms, shapes, prototype, "valueOf", value_of);
    let to_string = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "toString",
            length: 0,
            handler: boolean_to_string::<H>,
        },
    );
    define_data(heap, atoms, shapes, prototype, "toString", to_string);
}
fn boolean_constructor<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value =
        Value::boolean(machine.to_boolean(args.first().copied().unwrap_or(Value::UNDEFINED)));
    if constructing {
        let prototype = machine.intrinsics.boolean_prototype;
        return wrap_for_new_target(machine, value, prototype);
    }
    Ok(BuiltinOutcome::Value(value))
}
fn boolean_value_of<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value = machine.unbox_primitive(this, "Boolean.prototype.valueOf")?;
    match value.decode() {
        Some(bamts_native::Decoded::Boolean(_)) => Ok(BuiltinOutcome::Value(value)),
        _ => Err(type_error(
            "Boolean.prototype.valueOf called on incompatible receiver",
        )),
    }
}
fn boolean_to_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value = machine.unbox_primitive(this, "Boolean.prototype.toString")?;
    let Some(bamts_native::Decoded::Boolean(value)) = value.decode() else {
        return Err(type_error(
            "Boolean.prototype.toString called on incompatible receiver",
        ));
    };
    let text = EcmaString::encode(if value { "true" } else { "false" });
    allocate_string(machine, text).map(BuiltinOutcome::Value)
}
fn install_math<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let math = push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(builtins.object_prototype()),
            extensible: true,
            boxed_primitive: None,
        },
    );
    for (name, length, handler) in [
        ("abs", 1, math_abs::<H> as super::BuiltinHandler<H>),
        ("min", 2, math_min::<H>),
        ("max", 2, math_max::<H>),
        ("floor", 1, math_floor::<H>),
        ("ceil", 1, math_ceil::<H>),
        ("round", 1, math_round::<H>),
        ("trunc", 1, math_trunc::<H>),
        ("sign", 1, math_sign::<H>),
        ("pow", 2, math_pow::<H>),
        ("sqrt", 1, math_sqrt::<H>),
        ("random", 0, math_random::<H>),
        ("hypot", 2, math_hypot::<H>),
        ("log2", 1, math_log2::<H>),
        ("imul", 2, math_imul::<H>),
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
        define_data(heap, atoms, shapes, math, name, function);
    }
    define_to_string_tag(heap, shapes, math, builtins.symbol_to_string_tag(), "Math");
    globals.insert(EcmaString::encode("Math"), math);
    math::install(heap, atoms, shapes, builtins, math);
}
fn numeric_args<H: Host>(
    machine: &mut Machine<'_, H>,
    args: &[Value],
) -> Result<Vec<f64>, EvalFailure> {
    args.iter()
        .map(|value| machine.coerce_number_observable(*value).map(value_number))
        .collect()
}
macro_rules! unary_math {
    ($name:ident, $body:expr) => {
        fn $name<H: Host>(
            machine: &mut Machine<'_, H>,
            _this: Value,
            args: &[Value],
            _constructing: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let x = value_number(
                machine
                    .coerce_number_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?,
            ) as f64;
            Ok(BuiltinOutcome::Value(crate::number_value(($body)(x))))
        }
    };
}
unary_math!(math_abs, f64::abs);
unary_math!(math_floor, f64::floor);
unary_math!(math_ceil, f64::ceil);
unary_math!(math_trunc, f64::trunc);
unary_math!(math_sqrt, f64::sqrt);
unary_math!(math_log2, f64::log2);
/// The integer nearest `x`, ties toward positive infinity. Comparing the
/// distance from the floor avoids `x + 0.5`, which itself rounds: the largest
/// double below 0.5 would come back as 1. A negative `x` that rounds to zero
/// gives negative zero.
fn round_half_up(x: f64) -> f64 {
    if x.fract() == 0.0 || !x.is_finite() {
        return x;
    }
    let floor = x.floor();
    let rounded = if x - floor >= 0.5 { floor + 1.0 } else { floor };
    if rounded == 0.0 && x < 0.0 {
        -0.0
    } else {
        rounded
    }
}
fn math_round<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let x = args.first().copied().unwrap_or(Value::UNDEFINED);
    let x = value_number(machine.coerce_number_observable(x)?);
    Ok(BuiltinOutcome::Value(crate::number_value(round_half_up(x))))
}
fn math_sign<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let x = value_number(
        machine.coerce_number_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?,
    );
    let sign = if x == 0.0 || x.is_nan() {
        x
    } else {
        x.signum()
    };
    Ok(BuiltinOutcome::Value(crate::number_value(sign)))
}
fn math_min<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let numbers = numeric_args(machine, args)?;
    let value = numbers.into_iter().fold(f64::INFINITY, |a, b| {
        if a.is_nan() || b.is_nan() {
            f64::NAN
        } else if a == 0.0 && b == 0.0 {
            if a.is_sign_negative() || b.is_sign_negative() {
                -0.0
            } else {
                0.0
            }
        } else {
            a.min(b)
        }
    });
    Ok(BuiltinOutcome::Value(crate::number_value(value)))
}
fn math_max<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let numbers = numeric_args(machine, args)?;
    let value = numbers.into_iter().fold(f64::NEG_INFINITY, |a, b| {
        if a.is_nan() || b.is_nan() {
            f64::NAN
        } else if a == 0.0 && b == 0.0 {
            if a.is_sign_positive() || b.is_sign_positive() {
                0.0
            } else {
                -0.0
            }
        } else {
            a.max(b)
        }
    });
    Ok(BuiltinOutcome::Value(crate::number_value(value)))
}
fn math_pow<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let x = value_number(
        machine.coerce_number_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?,
    );
    let y = value_number(
        machine.coerce_number_observable(args.get(1).copied().unwrap_or(Value::UNDEFINED))?,
    );
    Ok(BuiltinOutcome::Value(crate::number_value(
        crate::number_exponentiate(x, y),
    )))
}
fn math_random<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(crate::number_value(
        machine.host.random(),
    )))
}
fn math_hypot<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let values = numeric_args(machine, args)?;
    let max = values.iter().map(|x| x.abs()).fold(0.0, f64::max);
    let result = if max.is_infinite() {
        f64::INFINITY
    } else if values.iter().any(|x| x.is_nan()) {
        f64::NAN
    } else if max == 0.0 {
        0.0
    } else {
        max * values.iter().map(|x| (x / max).powi(2)).sum::<f64>().sqrt()
    };
    Ok(BuiltinOutcome::Value(crate::number_value(result)))
}
fn math_imul<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let a = value_number(
        machine.coerce_number_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?,
    ) as u32;
    let b = value_number(
        machine.coerce_number_observable(args.get(1).copied().unwrap_or(Value::UNDEFINED))?,
    ) as u32;
    Ok(BuiltinOutcome::Value(Value::int32(a.wrapping_mul(b))))
}
fn install_globals<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    for (name, length, handler) in [
        (
            "parseInt",
            2,
            number::parse_int::<H> as super::BuiltinHandler<H>,
        ),
        ("parseFloat", 1, number::parse_float::<H>),
        ("isNaN", 1, number::global_is_nan::<H>),
        ("isFinite", 1, number::global_is_finite::<H>),
        ("encodeURIComponent", 1, string::encode_uri_component::<H>),
        ("decodeURIComponent", 1, string::decode_uri_component::<H>),
        ("unescape", 1, string::unescape::<H>),
        (
            "structuredClone",
            1,
            structured_clone::structured_clone::<H>,
        ),
    ] {
        let value = install_function(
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
        globals.insert(EcmaString::encode(name), value);
    }
    globals.insert(
        EcmaString::encode("Infinity"),
        crate::number_value(f64::INFINITY),
    );
    globals.insert(EcmaString::encode("NaN"), crate::number_value(f64::NAN));
    globals.insert(EcmaString::encode("undefined"), Value::UNDEFINED);
    number::share_global_parsers(heap, atoms, shapes, globals);
}
fn install_errors<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let error_prototype = push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(builtins.object_prototype()),
            extensible: true,
            boxed_primitive: None,
        },
    );
    let error_to_string = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "toString",
            length: 0,
            handler: error_to_string::<H>,
        },
    );
    define_data(
        heap,
        atoms,
        shapes,
        error_prototype,
        "toString",
        error_to_string,
    );
    install_error_type(
        InstallContext {
            heap: &mut *heap,
            atoms: &mut *atoms,
            globals: &mut *globals,
            builtins: &mut *builtins,
        },
        &mut *shapes,
        "Error",
        1,
        error_prototype,
        error_prototype,
    );
    for name in [
        "EvalError",
        "RangeError",
        "ReferenceError",
        "SyntaxError",
        "TypeError",
        "URIError",
        "AggregateError",
        "SuppressedError",
    ] {
        let prototype = push(
            heap,
            HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(error_prototype),
                extensible: true,
                boxed_primitive: None,
            },
        );
        let length = match name {
            "AggregateError" => 2,
            "SuppressedError" => 3,
            _ => 1,
        };
        install_error_type(
            InstallContext {
                heap: &mut *heap,
                atoms: &mut *atoms,
                globals: &mut *globals,
                builtins: &mut *builtins,
            },
            &mut *shapes,
            name,
            length,
            prototype,
            error_prototype,
        );
    }
}
struct InstallContext<'a, H: Host> {
    heap: &'a mut Heap,
    atoms: &'a mut crate::AtomTable,
    globals: &'a mut BTreeMap<EcmaString, Value>,
    builtins: &'a mut BuiltinTable<H>,
}

fn install_error_type<H: Host>(
    ctx: InstallContext<'_, H>,
    shapes: &mut crate::ShapeTable,
    name: &'static str,
    length: u32,
    prototype: Value,
    _error_prototype: Value,
) {
    let InstallContext {
        heap,
        atoms,
        globals,
        builtins,
    } = ctx;
    let name_value = push(heap, HeapEntry::String(EcmaString::encode(name)));
    let empty = push(heap, HeapEntry::String(EcmaString::default()));
    let HeapEntry::Object { properties, .. } = &mut heap[heap_index(prototype)] else {
        unreachable!()
    };
    properties.insert(
        shapes,
        PropertyKey::Named(atoms.intern_str("name")),
        Property::Data {
            value: name_value,
            writable: true,
            enumerable: false,
            configurable: true,
        },
    );
    properties.insert(
        shapes,
        PropertyKey::Named(atoms.intern_str("message")),
        Property::Data {
            value: empty,
            writable: true,
            enumerable: false,
            configurable: true,
        },
    );
    let constructor = install_constructor_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name,
            length,
            handler: error_constructor::<H>,
        },
    );
    builtins.set_constructor_prototype(heap, atoms, shapes, constructor, prototype);
    builtins.set_error_prototype(heap, constructor, prototype);
    globals.insert(EcmaString::encode(name), constructor);
}
fn define_error_field<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    name: &str,
    value: Value,
) -> Result<(), EvalFailure> {
    let key = PropertyKey::Named(machine.intern_str(name));
    machine.define_descriptor(
        object,
        key,
        Property::Data {
            value,
            writable: true,
            enumerable: false,
            configurable: true,
        },
    )
}
fn error_constructor<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let id = machine
        .current_builtin_id()
        .ok_or_else(|| type_error("invalid error constructor"))?;
    let name = machine.intrinsics.builtins.get(id).name;
    let default_prototype = machine.intrinsics.error_prototype(id);
    let new_target = machine.current_new_target();
    let prototype = if new_target != Value::UNDEFINED {
        machine
            .constructed_prototype(new_target)
            .unwrap_or(default_prototype)
    } else {
        default_prototype
    };
    let object = if machine.inherits_from_prototype(this, prototype)? {
        this
    } else {
        machine
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(prototype),
                extensible: true,
                boxed_primitive: None,
            })
            .map_err(EvalFailure::Runtime)?
    };
    let (message_index, options_index) = match name {
        "AggregateError" => {
            let errors = args.first().copied().unwrap_or(Value::UNDEFINED);
            let values = machine.iterable_values(errors)?;
            let array = allocate_array(machine, values)?;
            define_error_field(machine, object, "errors", array)?;
            (1, 2)
        }
        "SuppressedError" => {
            for (property, value) in [
                ("error", args.first().copied().unwrap_or(Value::UNDEFINED)),
                (
                    "suppressed",
                    args.get(1).copied().unwrap_or(Value::UNDEFINED),
                ),
            ] {
                define_error_field(machine, object, property, value)?;
            }
            (2, 3)
        }
        _ => (0, 1),
    };
    let message = args
        .get(message_index)
        .filter(|value| **value != Value::UNDEFINED)
        .map(|value| machine.to_string(*value))
        .transpose()?;
    if let Some(message) = &message {
        let text = allocate_string(machine, message.clone())?;
        define_error_field(machine, object, "message", text)?;
    }
    if let Some(options) = args
        .get(options_index)
        .copied()
        .filter(|value| *value != Value::UNDEFINED)
    {
        let cause_key = PropertyKey::Named(machine.intern_str("cause"));
        if machine.internal_has_property(options, &cause_key)? {
            let cause = machine.get_named_property(options, "cause")?;
            define_error_field(machine, object, "cause", cause)?;
        }
    }
    let mut stack = bamts_bytecode::EcmaStringBuilder::new();
    stack.push_utf8(name);
    if let Some(message) = &message
        && !message.is_empty()
    {
        stack.push_utf8(": ");
        for &unit in message.as_units() {
            stack.push_unit(unit);
        }
    }
    stack.push_utf8("\n    at <bamts>");
    let stack = allocate_string(machine, stack.finish())?;
    define_error_field(machine, object, "stack", stack)?;
    Ok(BuiltinOutcome::Value(object))
}
fn error_to_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if !machine.is_object(this) {
        return Err(type_error("Error.prototype.toString requires an object"));
    }
    let name_value = machine.get_named_property(this, "name")?;
    let name = match name_value {
        Value::UNDEFINED => EcmaString::encode("Error"),
        value => machine.coerce_string_observable(value)?,
    };
    let message_value = machine.get_named_property(this, "message")?;
    let message = match message_value {
        Value::UNDEFINED => EcmaString::encode(""),
        value => machine.coerce_string_observable(value)?,
    };
    let text = if name.is_empty() {
        message
    } else if message.is_empty() {
        name
    } else {
        let mut text = bamts_bytecode::EcmaStringBuilder::with_capacity(
            name.len_units()
                .saturating_add(message.len_units())
                .saturating_add(2),
        );
        for &unit in name.as_units() {
            text.push_unit(unit);
        }
        text.push_utf8(": ");
        for &unit in message.as_units() {
            text.push_unit(unit);
        }
        text.finish()
    };
    Ok(BuiltinOutcome::Value(allocate_string(machine, text)?))
}
mod machine_ops;
#[cfg(test)]
mod tests;
