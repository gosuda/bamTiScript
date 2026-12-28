//! Node-compatible `setTimeout`/`clearTimeout`, `setInterval`/`clearInterval`,
//! and `%Timeout.prototype%` (`ref`, `unref`, `hasRef`), installed only when
//! the host exposes a [`crate::TimerProvider`]. The builtins validate and
//! coerce their arguments; the machine owns the live timer table, keepalive
//! reference flags, ordering, and identifiers. An interval re-arms itself after
//! each fire until its handle is cleared.

use crate::heap::Heap;
use std::collections::BTreeMap;

use bamts_bytecode::EcmaString;
use bamts_native::Value;

use super::{define_data, install_function, push};
use crate::intrinsics::{BuiltinHandler, BuiltinOutcome, BuiltinTable};
use crate::{EvalFailure, HeapEntry, Host, Machine, PropertyMap, ThrowOrigin};

pub(crate) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let timeout_prototype = push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(builtins.object_prototype()),
            extensible: true,
            boxed_primitive: None,
        },
    );
    for (name, handler) in [
        ("ref", timeout_ref::<H> as BuiltinHandler<H>),
        ("unref", timeout_unref::<H>),
        ("hasRef", timeout_has_ref::<H>),
    ] {
        let method = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length: 0,
                handler,
            },
        );
        define_data(heap, atoms, shapes, timeout_prototype, name, method);
    }
    builtins.set_timeout_prototype(timeout_prototype);
    let timeout_ref_brand = push(
        heap,
        HeapEntry::PrivateName {
            description: EcmaString::encode("[[TimeoutRefed]]"),
        },
    );
    builtins.set_timeout_ref_brand(timeout_ref_brand);

    let set_timeout = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "setTimeout",
            length: 2,
            handler: set_timeout::<H>,
        },
    );
    globals.insert(EcmaString::encode("setTimeout"), set_timeout);
    let clear_timeout = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "clearTimeout",
            length: 1,
            handler: clear_timeout::<H>,
        },
    );
    globals.insert(EcmaString::encode("clearTimeout"), clear_timeout);
    let set_interval = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "setInterval",
            length: 2,
            handler: set_interval::<H>,
        },
    );
    globals.insert(EcmaString::encode("setInterval"), set_interval);
    let clear_interval = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "clearInterval",
            length: 1,
            handler: clear_interval::<H>,
        },
    );
    globals.insert(EcmaString::encode("clearInterval"), clear_interval);
}

fn timeout_ref<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "ref is not a constructor",
        }));
    }
    if this == Value::UNDEFINED || this == Value::NULL || !machine.is_object(this) {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Timeout.prototype.ref requires an object receiver",
        }));
    }
    machine.set_timeout_ref(this, true)?;
    Ok(BuiltinOutcome::Value(this))
}

fn timeout_unref<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "unref is not a constructor",
        }));
    }
    if this == Value::UNDEFINED || this == Value::NULL {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Timeout.prototype.unref requires a non-nullish receiver",
        }));
    }
    machine.set_timeout_ref(this, false)?;
    Ok(BuiltinOutcome::Value(this))
}

fn timeout_has_ref<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "hasRef is not a constructor",
        }));
    }
    if this == Value::UNDEFINED || this == Value::NULL {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "Timeout.prototype.hasRef requires a non-nullish receiver",
        }));
    }
    let value = machine
        .timeout_has_ref(this)?
        .map_or(Value::UNDEFINED, Value::boolean);
    Ok(BuiltinOutcome::Value(value))
}

fn set_timeout<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "setTimeout is not a constructor",
        }));
    }
    let callback = args.first().copied().unwrap_or(Value::UNDEFINED);
    // Callable validation precedes delay coercion so a coercion side effect
    // cannot arm a timer for a non-callable callback.
    if !machine.is_callable(callback)? {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "setTimeout callback is not a function",
        }));
    }
    let delay_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let delay_number = super::value_number(machine.coerce_number_observable(delay_arg)?);
    let delay_ms = clamp_delay(delay_number);
    let forwarded = args.get(2..).unwrap_or(&[]).to_vec();
    let handle = machine.schedule_timeout(callback, delay_ms, forwarded)?;
    Ok(BuiltinOutcome::Value(handle))
}

fn clear_timeout<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "clearTimeout is not a constructor",
        }));
    }
    let handle = args.first().copied().unwrap_or(Value::UNDEFINED);
    machine.clear_timeout(handle)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

fn set_interval<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "setInterval is not a constructor",
        }));
    }
    let callback = args.first().copied().unwrap_or(Value::UNDEFINED);
    // Callable validation precedes delay coercion so a coercion side effect
    // cannot arm a timer for a non-callable callback.
    if !machine.is_callable(callback)? {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "setInterval callback is not a function",
        }));
    }
    let delay_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let delay_number = super::value_number(machine.coerce_number_observable(delay_arg)?);
    let delay_ms = clamp_delay(delay_number);
    let forwarded = args.get(2..).unwrap_or(&[]).to_vec();
    let handle = machine.schedule_interval(callback, delay_ms, forwarded)?;
    Ok(BuiltinOutcome::Value(handle))
}

fn clear_interval<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "clearInterval is not a constructor",
        }));
    }
    let handle = args.first().copied().unwrap_or(Value::UNDEFINED);
    // Intervals and timeouts share the same handle/id space, so the same
    // machine-level clear path disposes either.
    machine.clear_timeout(handle)?;
    Ok(BuiltinOutcome::Value(Value::UNDEFINED))
}

/// Node 24 delay coercion: `NaN`, values below `1`, and values above
/// `2_147_483_647` clamp to `1`; every other value truncates toward zero to an
/// integer millisecond count.
fn clamp_delay(delay: f64) -> u32 {
    if !(1.0..=2_147_483_647.0).contains(&delay) {
        1
    } else {
        delay.trunc() as u32
    }
}
