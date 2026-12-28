use crate::heap::Heap;
use std::collections::BTreeMap;

use bamts_bytecode::EcmaString;
use bamts_native::{Decoded, Value};

use crate::intrinsics::{self, BuiltinDef, BuiltinOutcome, BuiltinTable};
use crate::{
    ArrayElementKind, EvalFailure, HeapEntry, Host, Machine, Property, PropertyKey, PropertyMap,
};

pub(crate) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let object_prototype = builtins.object_prototype();
    let console = object(heap, object_prototype);
    for (name, handler) in [
        ("log", console_log::<H> as _),
        ("warn", console_warn::<H> as _),
        ("error", console_error::<H> as _),
        ("debug", console_debug::<H> as _),
        ("info", console_info::<H> as _),
    ] {
        let function = register(
            heap,
            atoms,
            shapes,
            builtins,
            BuiltinDef {
                name,
                length: 0,
                handler,
            },
        );
        put(heap, atoms, shapes, console, name, function);
    }

    let stdout = stream(heap, atoms, shapes, builtins, "stdout", stdout_write::<H>);
    let stderr = stream(heap, atoms, shapes, builtins, "stderr", stderr_write::<H>);
    let env = intrinsics::push(
        heap,
        HeapEntry::ProcessEnv {
            prototype: Some(object_prototype),
            extensible: true,
        },
    );
    let argv = intrinsics::push(
        heap,
        HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&[]),
            elements: Vec::new(),
            properties: PropertyMap::default(),
            prototype: Some(builtins.array_prototype()),
            extensible: true,
            length_writable: true,
        },
    );
    let versions = object(heap, object_prototype);
    put_text(heap, atoms, shapes, versions, "node", "24.18.0");

    let process = object(heap, object_prototype);
    put(heap, atoms, shapes, process, "stdout", stdout);
    put(heap, atoms, shapes, process, "stderr", stderr);
    put(heap, atoms, shapes, process, "env", env);
    put(heap, atoms, shapes, process, "argv", argv);
    put_text(
        heap,
        atoms,
        shapes,
        process,
        "platform",
        node_platform_name(std::env::consts::OS),
    );
    put_text(heap, atoms, shapes, process, "version", "v24.18.0");
    put(heap, atoms, shapes, process, "versions", versions);
    let exit_code_getter = register(
        heap,
        atoms,
        shapes,
        builtins,
        BuiltinDef {
            name: "get",
            length: 0,
            handler: process_get_exit_code::<H>,
        },
    );
    let exit_code_setter = register(
        heap,
        atoms,
        shapes,
        builtins,
        BuiltinDef {
            name: "set",
            length: 1,
            handler: process_set_exit_code::<H>,
        },
    );
    define_data(
        heap,
        shapes,
        process,
        PropertyKey::Named(atoms.intern(EcmaString::encode("exitCode"))),
        Property::Accessor {
            getter: Some(exit_code_getter),
            setter: Some(exit_code_setter),
            enumerable: true,
            configurable: false,
        },
    );
    for (name, length, handler) in [
        ("exit", 1, process_exit::<H> as _),
        ("nextTick", 1, process_next_tick::<H> as _),
    ] {
        let function = register(
            heap,
            atoms,
            shapes,
            builtins,
            BuiltinDef {
                name,
                length,
                handler,
            },
        );
        put(heap, atoms, shapes, process, name, function);
    }

    let print_fn = register(
        heap,
        atoms,
        shapes,
        builtins,
        BuiltinDef {
            name: "print",
            length: 1,
            handler: print_fn::<H> as _,
        },
    );
    globals.insert(EcmaString::encode("print"), print_fn);
    globals.insert(EcmaString::encode("console"), console);
    globals.insert(EcmaString::encode("process"), process);

    let global_this = object(heap, object_prototype);
    for (name, value) in globals.iter() {
        if name.eq_ascii("Infinity") {
            crate::intrinsics::builtins::define_frozen_data(
                heap,
                atoms,
                shapes,
                global_this,
                "Infinity",
                *value,
            );
        } else if name.eq_ascii("NaN") {
            crate::intrinsics::builtins::define_frozen_data(
                heap,
                atoms,
                shapes,
                global_this,
                "NaN",
                *value,
            );
        } else if name.eq_ascii("undefined") {
            crate::intrinsics::builtins::define_frozen_data(
                heap,
                atoms,
                shapes,
                global_this,
                "undefined",
                *value,
            );
        } else {
            define_global_data(heap, atoms, shapes, global_this, name.clone(), *value);
        }
    }
    define_global_data(
        heap,
        atoms,
        shapes,
        global_this,
        EcmaString::encode("globalThis"),
        global_this,
    );
    define_global_data(
        heap,
        atoms,
        shapes,
        global_this,
        EcmaString::encode("global"),
        global_this,
    );
    globals.insert(EcmaString::encode("global"), global_this);
    globals.insert(EcmaString::encode("globalThis"), global_this);
}
fn stream<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    name: &'static str,
    handler: crate::intrinsics::BuiltinHandler<H>,
) -> Value {
    let stream = object(heap, builtins.object_prototype());
    let write = register(
        heap,
        atoms,
        shapes,
        builtins,
        BuiltinDef {
            name: "write",
            length: 1,
            handler,
        },
    );
    put(heap, atoms, shapes, stream, "write", write);
    put_text(heap, atoms, shapes, stream, "_name", name);
    stream
}

fn register<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    builtins: &mut BuiltinTable<H>,
    definition: BuiltinDef<H>,
) -> Value {
    let id = builtins.register(definition);
    let installed = builtins.get(id);
    intrinsics::native_function(heap, atoms, shapes, id, installed.name, installed.length)
}

fn object(heap: &mut Heap, prototype: Value) -> Value {
    intrinsics::push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            boxed_primitive: None,
            extensible: true,
        },
    )
}
fn put(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: &str,
    value: Value,
) {
    put_ecma(heap, atoms, shapes, object, EcmaString::encode(name), value);
}

fn define_data(
    heap: &mut Heap,
    shapes: &mut crate::ShapeTable,
    object: Value,
    key: PropertyKey,
    property: Property,
) {
    let index = heap_index(object);
    let properties = match &mut heap[index] {
        HeapEntry::Object { properties, .. }
        | HeapEntry::Array { properties, .. }
        | HeapEntry::NativeFunction { properties, .. } => properties,
        _ => unreachable!("host object installation target owns properties"),
    };
    properties.insert(shapes, key, property);
}

fn put_ecma(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: EcmaString,
    value: Value,
) {
    define_data(
        heap,
        shapes,
        object,
        PropertyKey::Named(atoms.intern(name)),
        Property::Data {
            value,
            writable: true,
            enumerable: true,
            configurable: true,
        },
    );
}

fn define_global_data(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: EcmaString,
    value: Value,
) {
    define_data(
        heap,
        shapes,
        object,
        PropertyKey::Named(atoms.intern(name)),
        Property::Data {
            value,
            writable: true,
            enumerable: false,
            configurable: true,
        },
    );
}

fn put_text(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    object: Value,
    name: &str,
    text: &str,
) {
    let value = intrinsics::push(heap, HeapEntry::String(EcmaString::encode(text)));
    put(heap, atoms, shapes, object, name, value);
}

fn heap_index(value: Value) -> usize {
    let Some(Decoded::HeapRef(id)) = value.decode() else {
        unreachable!("installer values are heap references");
    };
    id.slot() as usize - 1
}

fn console_log<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    console_write(machine, args, false)
}

fn console_warn<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    console_write(machine, args, true)
}

fn console_error<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    console_warn(machine, this, args, constructing)
}

fn console_debug<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    console_log(machine, this, args, constructing)
}

fn console_info<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    console_log(machine, this, args, constructing)
}

fn console_write<H: Host>(
    machine: &mut Machine<'_, H>,
    args: &[Value],
    stderr: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let mut line = String::new();
    for (index, value) in args.iter().copied().enumerate() {
        if index != 0 {
            line.push(' ');
        }
        line.push_str(&machine.console_format(value, true, 0)?);
    }
    line.push('\n');
    let line = EcmaString::encode(&line);
    if stderr {
        machine.host.write_stderr(&text_bytes_lossy(&line));
    } else {
        machine.host.write_stdout(&text_bytes_lossy(&line));
    }
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn print_fn<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let text = machine.to_string(args.first().copied().unwrap_or(Value::UNDEFINED))?;
    machine.host.write_stdout(&text_bytes_lossy(&text));
    machine.host.write_stdout(b"\n");
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

pub(crate) fn node_platform_name(rust_os: &str) -> &str {
    match rust_os {
        "macos" => "darwin",
        "windows" => "win32",
        other => other,
    }
}

pub(crate) fn throw_coded_error<H: Host>(
    machine: &mut Machine<'_, H>,
    constructor: &str,
    code: &str,
    message: &str,
) -> EvalFailure {
    let failure = machine.intrinsic_error(constructor, EcmaString::encode(message));
    let EvalFailure::ThrowValue(error_obj) = failure else {
        return failure;
    };
    let mark = machine.hold_temporaries(&[error_obj]);
    let defined = (|| {
        let code_val = machine
            .allocate(HeapEntry::String(EcmaString::encode(code)))
            .map_err(EvalFailure::Runtime)?;
        let key = PropertyKey::Named(machine.intern_str("code"));
        machine.define_descriptor(
            error_obj,
            key,
            Property::Data {
                value: code_val,
                writable: true,
                enumerable: true,
                configurable: true,
            },
        )
    })();
    machine.release_temporaries(mark);
    match defined {
        Ok(()) => EvalFailure::ThrowValue(error_obj),
        Err(failure) => failure,
    }
}

fn hex_nibble(unit: u16) -> Option<u8> {
    match unit {
        0x30..=0x39 => Some((unit - 0x30) as u8),
        0x41..=0x46 => Some((unit - 0x41 + 10) as u8),
        0x61..=0x66 => Some((unit - 0x61 + 10) as u8),
        _ => None,
    }
}

fn decode_hex_units(units: &[u16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(units.len() / 2);
    let mut iter = units.chunks_exact(2);
    for pair in &mut iter {
        let (Some(hi), Some(lo)) = (hex_nibble(pair[0]), hex_nibble(pair[1])) else {
            break;
        };
        out.push((hi << 4) | lo);
    }
    out
}

fn base64_sextet(unit: u16) -> Option<u8> {
    match unit {
        0x41..=0x5a => Some((unit - 0x41) as u8),
        0x61..=0x7a => Some((unit - 0x61 + 26) as u8),
        0x30..=0x39 => Some((unit - 0x30 + 52) as u8),
        0x2b | 0x2d => Some(62),
        0x2f | 0x5f => Some(63),
        _ => None,
    }
}

fn decode_base64_units(units: &[u16]) -> Vec<u8> {
    let mut sextets = Vec::with_capacity(units.len());
    for &unit in units {
        if unit == 0x3d {
            break;
        }
        if let Some(val) = base64_sextet(unit) {
            sextets.push(val);
        }
    }
    let mut out = Vec::with_capacity(sextets.len() * 3 / 4);
    let mut idx = 0;
    while idx + 4 <= sextets.len() {
        let (a, b, c, d) = (
            sextets[idx],
            sextets[idx + 1],
            sextets[idx + 2],
            sextets[idx + 3],
        );
        out.push((a << 2) | (b >> 4));
        out.push((b << 4) | (c >> 2));
        out.push((c << 6) | d);
        idx += 4;
    }
    let rem = sextets.len() - idx;
    if rem == 2 {
        let (a, b) = (sextets[idx], sextets[idx + 1]);
        out.push((a << 2) | (b >> 4));
    } else if rem == 3 {
        let (a, b, c) = (sextets[idx], sextets[idx + 1], sextets[idx + 2]);
        out.push((a << 2) | (b >> 4));
        out.push((b << 4) | (c >> 2));
    }
    out
}

fn encode_string_for_stream<H: Host>(
    machine: &mut Machine<'_, H>,
    text: &EcmaString,
    encoding_arg: Option<Value>,
) -> Result<Vec<u8>, EvalFailure> {
    let Some(enc_val) = encoding_arg else {
        return Ok(text_bytes_lossy(text));
    };
    let is_falsy_enc = match enc_val.decode() {
        Some(Decoded::Undefined | Decoded::Null | Decoded::Boolean(false)) => true,
        Some(Decoded::Int32(raw)) => raw == 0,
        Some(Decoded::Number(num)) => num == 0.0 || num.is_nan(),
        _ => false,
    };
    if is_falsy_enc || machine.is_callable(enc_val)? {
        return Ok(text_bytes_lossy(text));
    }
    let Some(enc_text) = machine.string_value(enc_val) else {
        let rendered = machine
            .to_string(enc_val)
            .map(|s| s.to_utf8_lossy())
            .unwrap_or_else(|_| "unknown".to_owned());
        return Err(throw_coded_error(
            machine,
            "TypeError",
            "ERR_UNKNOWN_ENCODING",
            &format!("Unknown encoding: {rendered}"),
        ));
    };
    let raw_enc = enc_text.to_utf8_lossy();
    match raw_enc.to_ascii_lowercase().as_str() {
        "" | "utf8" | "utf-8" => Ok(text_bytes_lossy(text)),
        "latin1" | "binary" | "ascii" => Ok(text
            .as_units()
            .iter()
            .map(|&unit| (unit & 0xff) as u8)
            .collect()),
        "utf16le" | "utf-16le" | "ucs2" | "ucs-2" => Ok(text
            .as_units()
            .iter()
            .flat_map(|&unit| unit.to_le_bytes())
            .collect()),
        "hex" => Ok(decode_hex_units(text.as_units())),
        "base64" | "base64url" => Ok(decode_base64_units(text.as_units())),
        _ => Err(throw_coded_error(
            machine,
            "TypeError",
            "ERR_UNKNOWN_ENCODING",
            &format!("Unknown encoding: {raw_enc}"),
        )),
    }
}

fn stream_write<H: Host>(
    machine: &mut Machine<'_, H>,
    args: &[Value],
    stderr: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let chunk = args.first().copied().unwrap_or(Value::UNDEFINED);
    let bytes = if let Some(text) = machine.string_value(chunk) {
        encode_string_for_stream(machine, &text, args.get(1).copied())?
    } else if let Some(index) = machine.runtime_slot(chunk).map_err(EvalFailure::Runtime)? {
        match &machine.heap[index] {
            HeapEntry::TypedArray { .. } => {
                let snap =
                    crate::intrinsics::builtins::typedarray::typed_array_snapshot(machine, chunk)?;
                if snap.bounds.detached || snap.bounds.out_of_bounds {
                    return Err(throw_coded_error(
                        machine,
                        "TypeError",
                        "ERR_INVALID_ARG_TYPE",
                        "Cannot write a detached or out-of-bounds TypedArray",
                    ));
                }
                let end = snap.byte_offset + snap.bounds.byte_length;
                snap.buffer
                    .with_bytes(machine, |raw| raw[snap.byte_offset..end].to_vec())?
            }
            HeapEntry::DataView {
                buffer,
                byte_offset,
                ..
            } => {
                let buffer_val = *buffer;
                let start = *byte_offset;
                let bounds =
                    crate::intrinsics::builtins::dataview::dataview_bounds(machine, chunk)?;
                if bounds.detached || bounds.out_of_bounds {
                    return Err(throw_coded_error(
                        machine,
                        "TypeError",
                        "ERR_INVALID_ARG_TYPE",
                        "Cannot write a detached or out-of-bounds DataView",
                    ));
                }
                let view_buf = crate::intrinsics::builtins::typedarray::ViewBuffer::from_value(
                    machine, buffer_val,
                )?;
                let end = start + bounds.byte_length;
                view_buf.with_bytes(machine, |raw| raw[start..end].to_vec())?
            }
            _ => {
                return Err(throw_coded_error(
                    machine,
                    "TypeError",
                    "ERR_INVALID_ARG_TYPE",
                    "The 'chunk' argument must be of type string or an instance of TypedArray or DataView",
                ));
            }
        }
    } else {
        return Err(throw_coded_error(
            machine,
            "TypeError",
            "ERR_INVALID_ARG_TYPE",
            "The 'chunk' argument must be of type string or an instance of TypedArray or DataView",
        ));
    };

    if stderr {
        machine.host.write_stderr(&bytes);
    } else {
        machine.host.write_stdout(&bytes);
    }
    Ok(BuiltinOutcome::Value(Value::TRUE))
}

fn stdout_write<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    stream_write(machine, args, false)
}

fn stderr_write<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    stream_write(machine, args, true)
}

const MIN_SAFE_EXIT_INTEGER: f64 = -9_007_199_254_740_991.0;
const MAX_SAFE_EXIT_INTEGER: f64 = 9_007_199_254_740_991.0;

fn parse_process_exit_code<H: Host>(
    machine: &mut Machine<'_, H>,
    arg: Value,
) -> Result<i32, EvalFailure> {
    if let Some(raw) = arg.as_int32() {
        return Ok(raw as i32);
    }
    let number = if let Some(Decoded::Number(number)) = arg.decode() {
        number
    } else if let Some(text) = machine.string_value(arg) {
        if text.is_empty() {
            return Err(throw_coded_error(
                machine,
                "TypeError",
                "ERR_INVALID_ARG_TYPE",
                "The 'code' argument must be of type number",
            ));
        }
        let parsed = crate::parse_number(&text);
        if parsed.is_nan() {
            return Err(throw_coded_error(
                machine,
                "TypeError",
                "ERR_INVALID_ARG_TYPE",
                "The 'code' argument must be of type number",
            ));
        }
        parsed
    } else {
        return Err(throw_coded_error(
            machine,
            "TypeError",
            "ERR_INVALID_ARG_TYPE",
            "The 'code' argument must be of type number",
        ));
    };
    if !number.is_finite()
        || number.fract() != 0.0
        || !(MIN_SAFE_EXIT_INTEGER..=MAX_SAFE_EXIT_INTEGER).contains(&number)
    {
        return Err(throw_coded_error(
            machine,
            "RangeError",
            "ERR_OUT_OF_RANGE",
            "The value of 'code' is out of range",
        ));
    }
    Ok(crate::to_int32(number))
}

fn process_get_exit_code<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value = match machine.exit_code {
        Some(code) => Value::int32(code as u32),
        None => Value::UNDEFINED,
    };
    Ok(BuiltinOutcome::Value(value))
}

fn process_set_exit_code<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    match args.first().copied() {
        None => machine.clear_process_exit_code(),
        Some(arg) if arg == Value::UNDEFINED || matches!(arg.decode(), Some(Decoded::Null)) => {
            machine.clear_process_exit_code();
        }
        Some(arg) => {
            let code = parse_process_exit_code(machine, arg)?;
            machine.set_process_exit_code(code);
        }
    }
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn process_exit<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let code = match args.first().copied() {
        None => machine.exiting_exit_code(0),
        Some(arg) if arg == Value::UNDEFINED => machine.exiting_exit_code(0),
        Some(arg) if matches!(arg.decode(), Some(Decoded::Null)) => 0,
        Some(arg) => parse_process_exit_code(machine, arg)?,
    };
    machine.set_process_exit_code(code);
    machine.exiting = true;
    Err(EvalFailure::Runtime(crate::RuntimeErrorKind::Cancelled))
}

fn process_next_tick<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let callback = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !machine.is_callable(callback)? {
        return Err(throw_coded_error(
            machine,
            "TypeError",
            "ERR_INVALID_ARG_TYPE",
            "The 'callback' argument must be of type function",
        ));
    }
    machine
        .enqueue_next_tick(callback, args.get(1..).unwrap_or(&[]))
        .map_err(EvalFailure::Runtime)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}
/// Node's `util.inspect` default `maxArrayLength` — show at most this many
/// elements of an Array or typed array, then append `... N more items`.
/// A `Uint8Array` is a bulk buffer, so unbounded formatting turns a 10 MB
/// log line into hundreds of megabytes of string allocation.
const INSPECT_MAX_ITEMS: usize = 100;

/// Joins formatted element strings, capping at [`INSPECT_MAX_ITEMS`] and
/// appending a `... N more items` marker like Node's `util.inspect`.
fn join_bounded(parts: Vec<String>, total: usize) -> String {
    if total <= INSPECT_MAX_ITEMS {
        parts.join(", ")
    } else {
        let remaining = total - INSPECT_MAX_ITEMS;
        format!("{}, ... {remaining} more items", parts.join(", "))
    }
}

impl<H: Host> Machine<'_, H> {
    fn console_format(
        &mut self,
        value: Value,
        top_level: bool,
        depth: usize,
    ) -> Result<String, EvalFailure> {
        match value.decode() {
            Some(Decoded::Undefined | Decoded::Uninitialized | Decoded::Hole) | None => {
                Ok("undefined".to_owned())
            }
            Some(Decoded::Null) => Ok("null".to_owned()),
            Some(Decoded::Boolean(value)) => Ok(value.to_string()),
            Some(Decoded::Int32(value)) => Ok((value as i32).to_string()),
            Some(Decoded::Number(value)) => Ok(crate::format_number(value)),
            Some(Decoded::HeapRef(_)) => {
                if let Some(slot) = self.string_slot(value) {
                    let text = self.flat_string(slot);
                    return if top_level {
                        Ok(env_value_text_lossy(&text))
                    } else {
                        Ok(quote(&text))
                    };
                }
                let index = self
                    .runtime_slot(value)
                    .map_err(EvalFailure::Runtime)?
                    .ok_or(EvalFailure::Runtime(
                        crate::RuntimeErrorKind::InvalidValue { value },
                    ))?;
                let elements = match &self.heap[index] {
                    HeapEntry::Array { elements, .. } => Some(elements.clone()),
                    _ => None,
                };
                if let Some(elements) = elements {
                    if depth >= 2 {
                        return Ok("[Array]".to_owned());
                    }
                    let total = elements.len();
                    let take = total.min(INSPECT_MAX_ITEMS);
                    let mut parts = Vec::with_capacity(take);
                    for element in &elements[..take] {
                        if *element == Value::HOLE {
                            parts.push("<1 empty item>".to_owned());
                        } else {
                            parts.push(self.console_format(*element, false, depth + 1)?);
                        }
                    }
                    return Ok(format!("[ {} ]", join_bounded(parts, total)));
                }
                let entries = self.console_entries(index);
                if let Some(entries) = entries {
                    if depth >= 2 {
                        return Ok("[Object]".to_owned());
                    }
                    let mut parts = Vec::new();
                    for (name, entry) in entries {
                        parts.push(format!(
                            "{}: {}",
                            inspect_key(&name),
                            self.console_format(entry, false, depth + 1)?
                        ));
                    }
                    return Ok(format!("{{ {} }}", parts.join(", ")));
                }
                match &self.heap[index] {
                    HeapEntry::Vacant => {
                        unreachable!("runtime_slot rejects vacant heap entries")
                    }
                    HeapEntry::String(_) | HeapEntry::Rope { .. } => {
                        unreachable!("string text is formatted before the heap match")
                    }
                    HeapEntry::Array { .. } => {
                        unreachable!("array text is formatted before the heap match")
                    }
                    HeapEntry::Object { .. }
                    | HeapEntry::Script { .. }
                    | HeapEntry::Date { .. }
                    | HeapEntry::Temporal { .. }
                    | HeapEntry::Intl { .. }
                    | HeapEntry::BuiltinIterator { .. }
                    | HeapEntry::Collection { .. }
                    | HeapEntry::Generator { .. }
                    | HeapEntry::AsyncGenerator { .. }
                    | HeapEntry::AsyncFromSync { .. }
                    | HeapEntry::Promise { .. }
                    | HeapEntry::DisposableStack { .. }
                    | HeapEntry::Timeout { .. } => {
                        unreachable!("object text is formatted before the heap match")
                    }
                    HeapEntry::BigInt(text) => Ok(format!("{text}n")),
                    HeapEntry::Symbol { description } => {
                        Ok(format!("Symbol({})", env_value_text_lossy(description)))
                    }
                    HeapEntry::PrivateName { description } => Ok(format!(
                        "PrivateName({})",
                        env_value_text_lossy(description)
                    )),
                    HeapEntry::TypedArray { kind, .. } => {
                        if depth >= 2 {
                            return Ok(format!("[{}]", kind.name()));
                        }
                        let (_, total, values) =
                            crate::intrinsics::builtins::typedarray::debug_elements(
                                self,
                                value,
                                INSPECT_MAX_ITEMS,
                            )?;
                        Ok(format!(
                            "{}({}) [ {} ]",
                            kind.name(),
                            total,
                            join_bounded(values, total)
                        ))
                    }
                    HeapEntry::ArrayBuffer { .. } => Ok("[ArrayBuffer]".to_owned()),
                    HeapEntry::SharedArrayBuffer { .. } => Ok("[SharedArrayBuffer]".to_owned()),
                    HeapEntry::DataView { .. } => Ok("[DataView]".to_owned()),
                    HeapEntry::Proxy { record } => {
                        let _ = record;
                        if self.is_callable(value)? {
                            Ok("[Function]".to_owned())
                        } else {
                            Ok("{}".to_owned())
                        }
                    }
                    HeapEntry::ProxyRevoker { .. } => Ok("[Function]".to_owned()),
                    HeapEntry::NativeFunction { .. } | HeapEntry::Function { .. } => {
                        Ok("[Function]".to_owned())
                    }
                    HeapEntry::RegExp { pattern, flags, .. } => Ok(format!(
                        "/{}/{}",
                        env_value_text_lossy(pattern),
                        env_value_text_lossy(flags),
                    )),
                    HeapEntry::Iterator { .. }
                    | HeapEntry::ProcessEnv { .. }
                    | HeapEntry::ModuleNamespace { .. }
                    | HeapEntry::ExternalModuleNamespace { .. }
                    | HeapEntry::HashState { .. }
                    | HeapEntry::PromiseResolver { .. }
                    | HeapEntry::PromiseAll { .. }
                    | HeapEntry::AsyncActivation { .. }
                    | HeapEntry::PromiseAllElement { .. }
                    | HeapEntry::WeakRef { .. }
                    | HeapEntry::FinalizationRegistry { .. } => Ok("{}".to_owned()),
                }
            }
        }
    }

    /// The enumerable string-keyed data properties of the object at `index`,
    /// with each key already resolved, so the caller's heap borrow ends.
    fn console_entries(&self, index: usize) -> Option<Vec<(EcmaString, Value)>> {
        let properties = match &self.heap[index] {
            HeapEntry::Object { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::Date { properties, .. }
            | HeapEntry::Temporal { properties, .. }
            | HeapEntry::Intl { properties, .. }
            | HeapEntry::BuiltinIterator { properties, .. }
            | HeapEntry::Collection { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::Timeout { properties, .. } => properties,
            _ => return None,
        };
        let mut entries = Vec::new();
        for (key, property) in properties.iter(&self.shapes) {
            if let (
                PropertyKey::Named(name),
                Property::Data {
                    value,
                    enumerable: true,
                    ..
                },
            ) = (key, property)
            {
                entries.push((self.atoms.resolve(*name).clone(), *value));
            }
        }
        Some(entries)
    }
}

fn quote(text: &EcmaString) -> String {
    let text = env_value_text_lossy(text);
    let escaped = text.replace('\\', "\\\\").replace('\'', "\\'");
    format!("'{escaped}'")
}

fn inspect_key(key: &EcmaString) -> String {
    let text = env_value_text_lossy(key);
    let mut chars = text.chars();
    let identifier = chars
        .next()
        .is_some_and(|first| first == '_' || first == '$' || first.is_ascii_alphabetic())
        && chars.all(|ch| ch == '_' || ch == '$' || ch.is_ascii_alphanumeric());
    if identifier { text } else { quote(key) }
}

pub(crate) fn text_bytes_lossy(text: &EcmaString) -> Vec<u8> {
    text.to_utf8_lossy().into_bytes()
}

pub(crate) fn env_value_text_lossy(text: &EcmaString) -> String {
    text.to_utf8_lossy()
}

#[cfg(test)]
mod tests {
    use bamts_bytecode::{
        Constant, ConstantId, EcmaString, Function, FunctionFlags, FunctionId, Instruction, Module,
        ModuleId, Program, ProgramModule, Verified,
    };
    use bamts_native::Value;

    use crate::{ArrayElementKind, HeapEntry, Host, Limits, Machine, PropertyMap};

    struct TestHost;
    impl Host for TestHost {}

    fn blank_program() -> Program<Verified> {
        let code = Module::new(
            vec![Constant::String(EcmaString::encode("test"))],
            vec![Function::new(
                None,
                0,
                0,
                1,
                FunctionFlags::default(),
                vec![Instruction::Halt],
                Vec::new(),
            )],
            FunctionId::new(0),
        )
        .verify()
        .expect("valid test module");
        Program::link(
            vec![ProgramModule {
                name: ConstantId::new(0),
                code,
                edges: Vec::new(),
                bindings: Vec::new(),
                exports: Vec::new(),
            }],
            ModuleId::new(0),
        )
        .expect("valid test program")
    }

    fn make_uint8array(machine: &mut Machine<'_, TestHost>, bytes: Vec<u8>) -> Value {
        let byte_length = bytes.len();
        let handle = crate::intrinsics::builtins::arraybuffer::ArrayBufferHandle::allocate(
            machine,
            byte_length,
            None,
        )
        .expect("allocation succeeds");
        handle
            .with_bytes_mut(machine, |target| target.copy_from_slice(&bytes))
            .expect("bytes copy succeeds");
        machine
            .allocate(HeapEntry::TypedArray {
                kind: crate::intrinsics::builtins::typedarray::ElementKind::Uint8,
                buffer: handle.value(),
                byte_offset: 0,
                byte_length: crate::intrinsics::builtins::typedarray::LengthSlot::Fixed(
                    byte_length,
                ),
                array_length: crate::intrinsics::builtins::typedarray::LengthSlot::Fixed(
                    byte_length,
                ),
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.builtins.typed_array_prototype(
                    crate::intrinsics::builtins::typedarray::ElementKind::Uint8,
                )),
                extensible: true,
            })
            .expect("allocation succeeds")
    }

    fn make_array(machine: &mut Machine<'_, TestHost>, elements: Vec<Value>) -> Value {
        machine
            .allocate(HeapEntry::Array {
                kind: ArrayElementKind::for_elements(&elements),
                elements,
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.array_prototype),
                extensible: true,
                length_writable: true,
            })
            .expect("allocation succeeds")
    }

    #[test]
    fn small_uint8array_format_is_unchanged() {
        let program = blank_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let value = make_uint8array(&mut machine, vec![10, 20, 30]);
        assert_eq!(
            machine.console_format(value, true, 0).unwrap(),
            "Uint8Array(3) [ 10, 20, 30 ]"
        );
    }

    #[test]
    fn large_uint8array_format_is_bounded() {
        let program = blank_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let value = make_uint8array(&mut machine, vec![0u8; 150]);
        let formatted = machine.console_format(value, true, 0).unwrap();
        assert!(
            formatted.starts_with("Uint8Array(150) [ "),
            "got: {formatted}"
        );
        assert!(
            formatted.ends_with("... 50 more items ]"),
            "got: {formatted}"
        );
        // 100 shown elements produce 99 inter-element commas plus 1 before the
        // marker — proving only the prefix was formatted, not all 150.
        assert_eq!(formatted.matches(',').count(), 100);
    }

    #[test]
    fn small_array_format_is_unchanged() {
        let program = blank_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let value = make_array(
            &mut machine,
            vec![Value::int32(1), Value::int32(2), Value::int32(3)],
        );
        assert_eq!(
            machine.console_format(value, true, 0).unwrap(),
            "[ 1, 2, 3 ]"
        );
    }

    #[test]
    fn large_array_format_is_bounded() {
        let program = blank_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let elements: Vec<Value> = (0..150).map(|_| Value::int32(0)).collect();
        let value = make_array(&mut machine, elements);
        let formatted = machine.console_format(value, true, 0).unwrap();
        assert!(formatted.starts_with("[ "), "got: {formatted}");
        assert!(
            formatted.ends_with("... 50 more items ]"),
            "got: {formatted}"
        );
        assert_eq!(formatted.matches(',').count(), 100);
    }

    #[test]
    fn exactly_cap_elements_are_not_truncated() {
        let program = blank_program();
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let bytes: Vec<u8> = (0..100u8).collect();
        let value = make_uint8array(&mut machine, bytes);
        let formatted = machine.console_format(value, true, 0).unwrap();
        assert!(!formatted.contains("more items"));
        assert!(formatted.starts_with("Uint8Array(100) [ "));
    }

    struct CapturingHost {
        stdout: Vec<u8>,
        stderr: Vec<u8>,
        exit_code: Option<i32>,
        env: std::collections::BTreeMap<String, String>,
    }

    impl CapturingHost {
        fn new() -> Self {
            Self {
                stdout: Vec::new(),
                stderr: Vec::new(),
                exit_code: None,
                env: std::collections::BTreeMap::new(),
            }
        }
    }

    impl Host for CapturingHost {
        fn write_stdout(&mut self, bytes: &[u8]) {
            self.stdout.extend_from_slice(bytes);
        }
        fn write_stderr(&mut self, bytes: &[u8]) {
            self.stderr.extend_from_slice(bytes);
        }
        fn exit_code(&self) -> Option<i32> {
            self.exit_code
        }
        fn set_exit_code(&mut self, code: i32) {
            self.exit_code = Some(code);
        }
        fn clear_exit_code(&mut self) {
            self.exit_code = None;
        }
        fn env(&self, name: &str) -> Option<&str> {
            self.env.get(name).map(String::as_str)
        }
        fn env_keys(&self) -> Vec<String> {
            self.env.keys().cloned().collect()
        }
        fn set_env(&mut self, name: &str, value: &str) {
            self.env.insert(name.to_owned(), value.to_owned());
        }
        fn delete_env(&mut self, name: &str) -> bool {
            self.env.remove(name).is_some()
        }
    }

    #[test]
    fn node_platform_mapping_covers_macos_windows_and_linux() {
        assert_eq!(super::node_platform_name("macos"), "darwin");
        assert_eq!(super::node_platform_name("windows"), "win32");
        assert_eq!(super::node_platform_name("linux"), "linux");
    }

    #[test]
    fn stream_write_handles_binary_views_encodings_and_rejects_bad_inputs_before_writing() {
        let program = blank_program();
        let mut host = CapturingHost::new();
        let mut machine = Machine::new(&program, &mut host, Limits::default());

        let buffer_handle = crate::intrinsics::builtins::arraybuffer::ArrayBufferHandle::allocate(
            &mut machine,
            4,
            None,
        )
        .unwrap();
        buffer_handle
            .with_bytes_mut(&mut machine, |dst| dst.copy_from_slice(&[9, 255, 0, 8]))
            .unwrap();
        let subview = machine
            .allocate(HeapEntry::TypedArray {
                kind: crate::intrinsics::builtins::typedarray::ElementKind::Uint8,
                buffer: buffer_handle.value(),
                byte_offset: 1,
                byte_length: crate::intrinsics::builtins::typedarray::LengthSlot::Fixed(2),
                array_length: crate::intrinsics::builtins::typedarray::LengthSlot::Fixed(2),
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.builtins.typed_array_prototype(
                    crate::intrinsics::builtins::typedarray::ElementKind::Uint8,
                )),
                extensible: true,
            })
            .unwrap();
        super::stdout_write(&mut machine, Value::UNDEFINED, &[subview], false).unwrap();

        let hex_chunk = machine
            .allocate(HeapEntry::String(EcmaString::encode("41")))
            .unwrap();
        let hex_enc = machine
            .allocate(HeapEntry::String(EcmaString::encode("hex")))
            .unwrap();
        super::stderr_write(&mut machine, Value::UNDEFINED, &[hex_chunk, hex_enc], false).unwrap();

        let bad_chunk_err =
            super::stdout_write(&mut machine, Value::UNDEFINED, &[Value::int32(42)], false)
                .unwrap_err();
        let crate::EvalFailure::ThrowValue(err_obj) = bad_chunk_err else {
            panic!("expected ThrowValue for invalid chunk");
        };
        let code_val = machine.get_named_property(err_obj, "code").unwrap();
        assert_eq!(
            machine.string_value(code_val).unwrap().to_utf8_lossy(),
            "ERR_INVALID_ARG_TYPE"
        );

        let bad_enc = machine
            .allocate(HeapEntry::String(EcmaString::encode("x-bad-encoding")))
            .unwrap();
        let bad_enc_err =
            super::stderr_write(&mut machine, Value::UNDEFINED, &[hex_chunk, bad_enc], false)
                .unwrap_err();
        let crate::EvalFailure::ThrowValue(err_obj) = bad_enc_err else {
            panic!("expected ThrowValue for invalid encoding");
        };
        let code_val = machine.get_named_property(err_obj, "code").unwrap();
        assert_eq!(
            machine.string_value(code_val).unwrap().to_utf8_lossy(),
            "ERR_UNKNOWN_ENCODING"
        );

        assert_eq!(host.stdout, vec![255, 0]);
        assert_eq!(host.stderr, b"A");
    }

    #[test]
    fn process_env_enumeration_descriptors_and_spread_stay_isolated_and_coherent() {
        let program = blank_program();
        let mut host_a = CapturingHost::new();
        host_a.set_env("BAMTS_SYNTH_A", "initial");
        let mut host_b = CapturingHost::new();
        host_b.set_env("BAMTS_SYNTH_B", "other");

        {
            let mut machine_a = Machine::new(&program, &mut host_a, Limits::default());
            let process = machine_a.intrinsics.global("process").unwrap();
            let env = machine_a.get_named_property(process, "env").unwrap();
            let key = crate::PropertyKey::Named(machine_a.intern_str("BAMTS_SYNTH_A"));

            assert_eq!(machine_a.internal_own_property_keys(env).unwrap().len(), 1);
            let desc = machine_a
                .internal_get_own_property(env, &key)
                .unwrap()
                .expect("descriptor exists");
            assert_eq!(desc.writable, Some(true));
            assert_eq!(desc.enumerable, Some(true));
            assert_eq!(desc.configurable, Some(true));
            assert_eq!(
                machine_a
                    .string_value(desc.value.unwrap())
                    .unwrap()
                    .to_utf8_lossy(),
                "initial"
            );

            let spread_target = machine_a
                .allocate(HeapEntry::Object {
                    properties: PropertyMap::default(),
                    prototype: Some(machine_a.intrinsics.object_prototype),
                    boxed_primitive: None,
                    extensible: true,
                })
                .unwrap();
            let empty_excluded = machine_a
                .allocate(HeapEntry::Array {
                    kind: ArrayElementKind::for_elements(&[]),
                    elements: Vec::new(),
                    properties: PropertyMap::default(),
                    prototype: Some(machine_a.intrinsics.array_prototype),
                    extensible: true,
                    length_writable: true,
                })
                .unwrap();
            machine_a
                .copy_data_properties(spread_target, env, empty_excluded)
                .unwrap();
            let copied = machine_a
                .get_named_property(spread_target, "BAMTS_SYNTH_A")
                .unwrap();
            assert_eq!(
                machine_a.string_value(copied).unwrap().to_utf8_lossy(),
                "initial"
            );

            assert!(machine_a.internal_delete(env, &key).unwrap());
            assert!(
                machine_a
                    .internal_get_own_property(env, &key)
                    .unwrap()
                    .is_none()
            );
            assert!(
                machine_a
                    .internal_own_property_keys(env)
                    .unwrap()
                    .is_empty()
            );
        }

        {
            let mut machine_b = Machine::new(&program, &mut host_b, Limits::default());
            let process = machine_b.intrinsics.global("process").unwrap();
            let env = machine_b.get_named_property(process, "env").unwrap();
            let key_a = crate::PropertyKey::Named(machine_b.intern_str("BAMTS_SYNTH_A"));
            let key_b = crate::PropertyKey::Named(machine_b.intern_str("BAMTS_SYNTH_B"));
            assert!(
                machine_b
                    .internal_get_own_property(env, &key_a)
                    .unwrap()
                    .is_none()
            );
            assert!(
                machine_b
                    .internal_get_own_property(env, &key_b)
                    .unwrap()
                    .is_some()
            );
        }
    }

    #[test]
    fn process_next_tick_validates_synchronously_and_survives_forced_gc() {
        let program = blank_program();
        let mut host = CapturingHost::new();
        let mut machine = Machine::new(&program, &mut host, Limits::default());

        let err = super::process_next_tick(&mut machine, Value::UNDEFINED, &[], false).unwrap_err();
        let crate::EvalFailure::ThrowValue(err_obj) = err else {
            panic!("expected ThrowValue for missing callback");
        };
        let code_val = machine.get_named_property(err_obj, "code").unwrap();
        assert_eq!(
            machine.string_value(code_val).unwrap().to_utf8_lossy(),
            "ERR_INVALID_ARG_TYPE"
        );

        let print = machine.intrinsics.global("print").unwrap();
        let arg = machine
            .allocate(HeapEntry::String(EcmaString::encode("tick-payload")))
            .unwrap();
        let ret =
            super::process_next_tick(&mut machine, Value::UNDEFINED, &[print, arg], false).unwrap();
        assert!(matches!(
            ret,
            crate::intrinsics::BuiltinOutcome::Value(v) if v == Value::UNDEFINED
        ));
        assert!(
            machine.host.stdout.is_empty(),
            "callback must not run synchronously"
        );
        assert!(machine.machine_bytes > 0);

        // Allocate garbage and trigger GC before draining nextTick
        for i in 0..64 {
            let _ = machine.allocate(HeapEntry::String(EcmaString::encode(&format!(
                "garbage-{i}"
            ))));
        }
        machine.collect_garbage();
        let report = machine.drain_microtasks().unwrap();
        assert_eq!(report.executed, 1);
        assert!(report.uncaught.is_empty());
        assert_eq!(machine.machine_bytes, 0);
        assert_eq!(host.stdout, b"tick-payload\n");
    }

    #[test]
    fn process_exit_sets_exiting_flag_and_allows_second_embedded_invocation() {
        let program = blank_program();
        let mut host = CapturingHost::new();
        {
            let mut machine = Machine::new(&program, &mut host, Limits::default());
            let chunk = machine
                .allocate(HeapEntry::String(EcmaString::encode("before-exit")))
                .unwrap();
            super::stdout_write(&mut machine, Value::UNDEFINED, &[chunk], false).unwrap();
            let outcome =
                super::process_exit(&mut machine, Value::UNDEFINED, &[Value::int32(23)], false);
            assert!(matches!(
                outcome,
                Err(crate::EvalFailure::Runtime(
                    crate::RuntimeErrorKind::Cancelled
                ))
            ));
            assert!(machine.exiting);
        }
        assert_eq!(host.exit_code, Some(23));
        assert_eq!(host.stdout, b"before-exit");

        // Second embedded invocation on the same host runs cleanly without stale exiting state.
        let second = Machine::new(&program, &mut host, Limits::default())
            .run()
            .expect("second invocation succeeds");
        assert_eq!(second.outcome.exit_code, 0);
        assert_eq!(host.stdout, b"before-exit");
    }

    #[test]
    fn host_review_regressions_cover_null_exit_falsy_encoding_and_tick_budget() {
        let program = blank_program();
        let mut host = CapturingHost::new();
        {
            let mut machine = Machine::new(&program, &mut host, Limits::default());
            let chunk = machine
                .allocate(HeapEntry::String(EcmaString::encode("ok")))
                .unwrap();
            super::stdout_write(&mut machine, Value::UNDEFINED, &[chunk, Value::NULL], false)
                .unwrap();
            let empty_enc = machine
                .allocate(HeapEntry::String(EcmaString::encode("")))
                .unwrap();
            super::stdout_write(&mut machine, Value::UNDEFINED, &[chunk, empty_enc], false)
                .unwrap();

            let exit_res =
                super::process_exit(&mut machine, Value::UNDEFINED, &[Value::NULL], false);
            assert!(matches!(
                exit_res,
                Err(crate::EvalFailure::Runtime(
                    crate::RuntimeErrorKind::Cancelled
                ))
            ));
        }
        assert_eq!(host.stdout, b"okok");
        assert_eq!(host.exit_code, Some(0));

        let tight_limits = Limits {
            max_heap_bytes: 256,
            ..Limits::default()
        };
        let mut tight_host = CapturingHost::new();
        let mut tight_machine = Machine::new(&program, &mut tight_host, tight_limits);
        let print = tight_machine.intrinsics.global("print").unwrap();
        let mut call_args = vec![print];
        call_args.extend((0..64).map(Value::int32));
        let budget_err =
            super::process_next_tick(&mut tight_machine, Value::UNDEFINED, &call_args, false)
                .unwrap_err();
        assert!(matches!(
            budget_err,
            crate::EvalFailure::Runtime(crate::RuntimeErrorKind::HeapByteLimitExceeded {
                limit: 256
            })
        ));
        assert_eq!(tight_machine.machine_bytes, 0);
    }

    #[test]
    fn process_exit_code_accessor_validates_coerces_clears_and_propagates_to_completion() {
        use bamts_bytecode::Register;

        let mut host = CapturingHost::new();
        {
            let program = blank_program();
            let mut machine = Machine::new(&program, &mut host, Limits::default());
            let initial =
                super::process_get_exit_code(&mut machine, Value::UNDEFINED, &[], false).unwrap();
            assert!(
                matches!(initial, crate::intrinsics::BuiltinOutcome::Value(v) if v == Value::UNDEFINED)
            );

            super::process_set_exit_code(
                &mut machine,
                Value::UNDEFINED,
                &[Value::int32(17)],
                false,
            )
            .unwrap();
            assert_eq!(machine.exit_code, Some(17));
            let got_17 =
                super::process_get_exit_code(&mut machine, Value::UNDEFINED, &[], false).unwrap();
            assert!(
                matches!(got_17, crate::intrinsics::BuiltinOutcome::Value(v) if v == Value::int32(17))
            );

            let str_code = machine
                .allocate(HeapEntry::String(EcmaString::encode(" -5 ")))
                .unwrap();
            super::process_set_exit_code(&mut machine, Value::UNDEFINED, &[str_code], false)
                .unwrap();
            assert_eq!(machine.exit_code, Some(-5));
            let got_neg5 =
                super::process_get_exit_code(&mut machine, Value::UNDEFINED, &[], false).unwrap();
            assert!(matches!(
                got_neg5,
                crate::intrinsics::BuiltinOutcome::Value(v) if v == Value::int32((-5_i32) as u32)
            ));

            // 2 ** 40 is a safe integer that wraps modulo 2^32 to 0, matching Node's Int32 slot.
            super::process_set_exit_code(
                &mut machine,
                Value::UNDEFINED,
                &[Value::number(1_099_511_627_776.0)],
                false,
            )
            .unwrap();
            assert_eq!(machine.exit_code, Some(0));

            super::process_set_exit_code(
                &mut machine,
                Value::UNDEFINED,
                &[Value::int32(19)],
                false,
            )
            .unwrap();

            // Invalid inputs throw coded errors without clobbering the active exitCode.
            let empty_str = machine
                .allocate(HeapEntry::String(EcmaString::encode("")))
                .unwrap();
            let bad_str = machine
                .allocate(HeapEntry::String(EcmaString::encode("abc")))
                .unwrap();
            let frac_str = machine
                .allocate(HeapEntry::String(EcmaString::encode("1.5")))
                .unwrap();
            for (bad, expected_code) in [
                (empty_str, "ERR_INVALID_ARG_TYPE"),
                (bad_str, "ERR_INVALID_ARG_TYPE"),
                (Value::TRUE, "ERR_INVALID_ARG_TYPE"),
                (Value::number(1.5), "ERR_OUT_OF_RANGE"),
                (frac_str, "ERR_OUT_OF_RANGE"),
                (Value::number(f64::NAN), "ERR_OUT_OF_RANGE"),
                (Value::number(f64::INFINITY), "ERR_OUT_OF_RANGE"),
                (Value::number(9_007_199_254_740_992.0), "ERR_OUT_OF_RANGE"),
            ] {
                let err =
                    super::process_set_exit_code(&mut machine, Value::UNDEFINED, &[bad], false)
                        .unwrap_err();
                let crate::EvalFailure::ThrowValue(err_obj) = err else {
                    panic!("expected coded JS error object");
                };
                let code_val = machine.get_named_property(err_obj, "code").unwrap();
                assert_eq!(
                    machine.string_value(code_val).unwrap().to_utf8_lossy(),
                    expected_code
                );
                assert_eq!(machine.exit_code, Some(19));
            }

            // Clearing via null or undefined resets both Machine and Host state.
            super::process_set_exit_code(&mut machine, Value::UNDEFINED, &[Value::NULL], false)
                .unwrap();
            assert_eq!(machine.exit_code, None);
            let cleared =
                super::process_get_exit_code(&mut machine, Value::UNDEFINED, &[], false).unwrap();
            assert!(
                matches!(cleared, crate::intrinsics::BuiltinOutcome::Value(v) if v == Value::UNDEFINED)
            );
        }
        assert_eq!(host.exit_code, None);

        // Bytecode program setting `process.exitCode = 29` and finishing normally propagates 29.
        let code = Module::new(
            vec![
                Constant::String(EcmaString::encode("entry")),
                Constant::String(EcmaString::encode("process")),
                Constant::String(EcmaString::encode("exitCode")),
                Constant::Int32(29),
            ],
            vec![Function::new(
                None,
                0,
                0,
                3,
                FunctionFlags::default(),
                vec![
                    Instruction::LoadGlobal {
                        dst: Register::new(0),
                        name: ConstantId::new(1),
                    },
                    Instruction::LoadConst {
                        dst: Register::new(1),
                        constant: ConstantId::new(2),
                    },
                    Instruction::LoadConst {
                        dst: Register::new(2),
                        constant: ConstantId::new(3),
                    },
                    Instruction::SetProperty {
                        object: Register::new(0),
                        key: Register::new(1),
                        value: Register::new(2),
                    },
                    Instruction::Halt,
                ],
                Vec::new(),
            )],
            FunctionId::new(0),
        )
        .verify()
        .expect("verified exitCode module");
        let program = Program::link(
            vec![ProgramModule {
                name: ConstantId::new(0),
                code,
                edges: Vec::new(),
                bindings: Vec::new(),
                exports: Vec::new(),
            }],
            ModuleId::new(0),
        )
        .expect("linked exitCode program");

        let mut vm_host = CapturingHost::new();
        let vm_exec = Machine::new(&program, &mut vm_host, Limits::default())
            .run()
            .expect("vm normal completion");
        assert_eq!(vm_exec.outcome.exit_code, 29);
        assert_eq!(vm_host.exit_code, Some(29));
    }
}
