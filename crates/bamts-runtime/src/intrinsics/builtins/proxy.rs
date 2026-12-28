use crate::heap::Heap;
use std::collections::BTreeSet;

use bamts_bytecode::EcmaString;
use bamts_native::{Decoded, SlotId, Value};

use super::property_descriptor::{
    PropertyDescriptor, complete_property_descriptor, from_property_descriptor,
    is_compatible_property_descriptor, to_property_descriptor,
};
use super::{
    allocate_array, allocate_string, define_data, install_function, to_integer_or_infinity,
    type_error,
};
use crate::intrinsics::{BuiltinOutcome, BuiltinTable};
use crate::{
    EvalFailure, HeapEntry, Host, Machine, Property, PropertyKey, PropertyMap, RUNTIME_HEAP_SEGMENT,
};

/// The live/revoked state is one enum so a revoked proxy cannot retain either
/// target or handler. This mirrors ValidateNonRevokedProxy and makes the two GC
/// edges disappear in the same transition.
#[derive(Clone, Debug)]
enum ProxyState {
    Live { target: Value, handler: Value },
    Revoked,
}

/// Payload owned by `HeapEntry::Proxy`.
///
/// Callability and constructability are fixed by ProxyCreate. They remain on a
/// revoked proxy because revocation changes what invocation does, not whether
/// the value has the corresponding internal method.
#[derive(Clone, Debug)]
pub(crate) struct ProxyRecord {
    state: ProxyState,
    callable: bool,
    constructable: bool,
}

impl ProxyRecord {
    pub(crate) fn is_callable(&self) -> bool {
        self.callable
    }

    pub(crate) fn is_constructor(&self) -> bool {
        self.constructable
    }

    /// The target of a live proxy; a revoked proxy has none.
    pub(crate) fn live_target(&self) -> Option<Value> {
        match self.state {
            ProxyState::Live { target, .. } => Some(target),
            ProxyState::Revoked => None,
        }
    }

    pub(crate) fn for_each_value(&self, mut visit: impl FnMut(Value)) {
        if let ProxyState::Live { target, handler } = &self.state {
            visit(*target);
            visit(*handler);
        }
    }

    fn live(&self) -> Result<(Value, Value), EvalFailure> {
        match &self.state {
            ProxyState::Live { target, handler } => Ok((*target, *handler)),
            ProxyState::Revoked => Err(type_error("operation on revoked Proxy")),
        }
    }

    fn revoke(&mut self) {
        self.state = ProxyState::Revoked;
    }
}
/// Per-revoker state. `take` makes revocation idempotent and releases the
/// revoker's GC edge before any user-observable operation can re-enter.
#[derive(Clone, Debug)]
pub(crate) struct ProxyRevokerRecord {
    proxy: Option<Value>,
}

impl ProxyRevokerRecord {
    pub(crate) fn for_each_value(&self, mut visit: impl FnMut(Value)) {
        if let Some(proxy) = self.proxy {
            visit(proxy);
        }
    }
}

pub(super) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut std::collections::BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let constructor = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "Proxy",
            length: 2,
            handler: constructor::<H>,
        },
    );
    let revocable = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "revocable",
            length: 2,
            handler: revocable::<H>,
        },
    );
    define_data(heap, atoms, shapes, constructor, "revocable", revocable);
    globals.insert(EcmaString::encode("Proxy"), constructor);
}

fn constructor<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if !constructing {
        return Err(type_error("Proxy constructor requires new"));
    }
    Ok(BuiltinOutcome::Value(create(
        machine,
        args.first().copied().unwrap_or(Value::UNDEFINED),
        args.get(1).copied().unwrap_or(Value::UNDEFINED),
    )?))
}

fn revocable<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if constructing {
        return Err(type_error("Proxy.revocable is not a constructor"));
    }
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let handler = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let proxy = machine.with_native_roots(&[target, handler], |machine| {
        create(machine, target, handler)
    })?;
    let revoker = machine.with_native_roots(&[proxy], |machine| proxy_revoker(machine, proxy))?;
    let result = machine.with_native_roots(&[proxy, revoker], |machine| {
        machine
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.object_prototype),
                boxed_primitive: None,
                extensible: true,
            })
            .map_err(EvalFailure::Runtime)
    })?;
    machine.with_native_roots(&[proxy, revoker, result], |machine| {
        for (name, value) in [("proxy", proxy), ("revoke", revoker)] {
            let key = PropertyKey::Named(machine.intern_str(name));
            machine.define_descriptor(
                result,
                key,
                Property::Data {
                    value,
                    writable: true,
                    enumerable: true,
                    configurable: true,
                },
            )?;
        }
        Ok(BuiltinOutcome::Value(result))
    })
}

fn proxy_revoker<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
) -> Result<Value, EvalFailure> {
    let name = allocate_string(machine, EcmaString::default())?;
    let mut properties = PropertyMap::default();
    let length_atom = PropertyKey::Named(machine.intern_str("length"));
    properties.insert(
        &mut machine.shapes,
        length_atom,
        Property::Data {
            value: Value::int32(0),
            writable: false,
            enumerable: false,
            configurable: true,
        },
    );
    let name_atom = PropertyKey::Named(machine.intern_str("name"));
    properties.insert(
        &mut machine.shapes,
        name_atom,
        Property::Data {
            value: name,
            writable: false,
            enumerable: false,
            configurable: true,
        },
    );
    machine
        .allocate(HeapEntry::ProxyRevoker {
            record: ProxyRevokerRecord { proxy: Some(proxy) },
            properties,
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)
}

pub(crate) fn call_revoker<H: Host>(
    machine: &mut Machine<'_, H>,
    revoker: Value,
) -> Result<Value, EvalFailure> {
    let Some(revoker_index) = machine
        .runtime_slot(revoker)
        .map_err(EvalFailure::Runtime)?
    else {
        return Err(type_error("Proxy revoker receiver is invalid"));
    };
    let proxy = {
        let HeapEntry::ProxyRevoker { record, .. } = &mut machine.heap[revoker_index] else {
            return Err(type_error("Proxy revoker receiver is invalid"));
        };
        record.proxy.take()
    };
    let Some(proxy) = proxy else {
        return Ok(Value::UNDEFINED);
    };
    let Some(proxy_index) = machine.runtime_slot(proxy).map_err(EvalFailure::Runtime)? else {
        return Ok(Value::UNDEFINED);
    };
    if let HeapEntry::Proxy { record } = &mut machine.heap[proxy_index] {
        record.revoke();
    }
    Ok(Value::UNDEFINED)
}

/// ECMA-262 ProxyCreate.
/// https://tc39.es/ecma262/#sec-proxycreate
pub(crate) fn create<H: Host>(
    machine: &mut Machine<'_, H>,
    target: Value,
    handler: Value,
) -> Result<Value, EvalFailure> {
    if !machine.is_object(target) {
        return Err(type_error("Proxy target must be an object"));
    }
    if !machine.is_object(handler) {
        return Err(type_error("Proxy handler must be an object"));
    }
    let callable = machine.is_callable(target)?;
    let constructable = machine.is_constructor(target)?;
    machine.with_native_roots(&[target, handler], |machine| {
        machine
            .allocate(HeapEntry::Proxy {
                record: ProxyRecord {
                    state: ProxyState::Live { target, handler },
                    callable,
                    constructable,
                },
            })
            .map_err(EvalFailure::Runtime)
    })
}

fn record<H: Host>(machine: &Machine<'_, H>, proxy: Value) -> Result<ProxyRecord, EvalFailure> {
    let Some(index) = machine.runtime_slot(proxy).map_err(EvalFailure::Runtime)? else {
        return Err(type_error("Proxy internal method receiver is not a Proxy"));
    };
    match &machine.heap[index] {
        HeapEntry::Proxy { record } => Ok(record.clone()),
        _ => Err(type_error("Proxy internal method receiver is not a Proxy")),
    }
}

fn live<H: Host>(machine: &Machine<'_, H>, proxy: Value) -> Result<(Value, Value), EvalFailure> {
    record(machine, proxy)?.live()
}

fn get_method<H: Host>(
    machine: &mut Machine<'_, H>,
    handler: Value,
    name: &'static str,
) -> Result<Option<Value>, EvalFailure> {
    let key = PropertyKey::Named(machine.intern_str(name));
    let method = machine.with_native_roots(&[handler], |machine| {
        machine.internal_get(handler, &key, handler)
    })?;
    if matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
        return Ok(None);
    }
    if !machine.is_callable(method)? {
        return Err(type_error("Proxy handler trap is not callable"));
    }
    Ok(Some(method))
}

fn key_root(key: &PropertyKey) -> Value {
    match key {
        PropertyKey::Named(_) => Value::UNDEFINED,
        PropertyKey::Symbol(index) | PropertyKey::Private(index) => Value::heap_ref(
            SlotId::from_parts(RUNTIME_HEAP_SEGMENT, index + 1)
                .expect("property-key heap slots are nonzero"),
        ),
    }
}

fn descriptor_roots(descriptor: Option<PropertyDescriptor>) -> [Value; 3] {
    match descriptor {
        Some(descriptor) => [
            descriptor.value.unwrap_or(Value::UNDEFINED),
            descriptor.getter.unwrap_or(Value::UNDEFINED),
            descriptor.setter.unwrap_or(Value::UNDEFINED),
        ],
        None => [Value::UNDEFINED; 3],
    }
}

fn key_value<H: Host>(
    machine: &mut Machine<'_, H>,
    key: &PropertyKey,
) -> Result<Value, EvalFailure> {
    match key {
        PropertyKey::Named(name) => {
            let text = machine.resolve_atom(*name).clone();
            allocate_string(machine, text)
        }
        PropertyKey::Symbol(index) | PropertyKey::Private(index) => Ok(Value::heap_ref(
            SlotId::from_parts(RUNTIME_HEAP_SEGMENT, index + 1)
                .expect("property-key heap slots are nonzero"),
        )),
    }
}

fn proxy_key<H: Host>(
    machine: &mut Machine<'_, H>,
    value: Value,
) -> Result<PropertyKey, EvalFailure> {
    let Some(index) = machine.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
        return Err(type_error("Proxy ownKeys trap returned a non-property key"));
    };
    let is_string = matches!(
        &machine.heap[index],
        HeapEntry::String(_) | HeapEntry::Rope { .. }
    );
    let text = if is_string {
        machine.flat_string(index)
    } else {
        match &machine.heap[index] {
            HeapEntry::Symbol { .. } => return Ok(PropertyKey::Symbol(index as u32)),
            _ => {
                return Err(type_error("Proxy ownKeys trap returned a non-property key"));
            }
        }
    };
    Ok(PropertyKey::Named(machine.intern(text)))
}

fn trap_property_key_list<H: Host>(
    machine: &mut Machine<'_, H>,
    source: Value,
) -> Result<Vec<PropertyKey>, EvalFailure> {
    if !machine.is_object(source) {
        return Err(type_error("Proxy ownKeys trap result is not an object"));
    }
    machine.with_extendable_native_roots(&[source], |machine, root_depth| {
        let length_key = PropertyKey::Named(machine.intern_str("length"));
        let length_value = machine.internal_get(source, &length_key, source)?;
        let length = machine
            .with_native_roots(&[length_value], |machine| {
                to_integer_or_infinity(machine, length_value)
            })?
            .clamp(0.0, 9_007_199_254_740_991.0);
        if length > f64::from(machine.limits.max_argument_count) {
            return Err(crate::EvalFailure::Runtime(
                crate::RuntimeErrorKind::ArgumentLimitExceeded {
                    limit: machine.limits.max_argument_count,
                    requested: length.min(f64::from(u32::MAX)) as u32,
                },
            ));
        }
        let mut keys = Vec::with_capacity(length as usize);
        let mut seen = BTreeSet::new();
        for index in 0..length as usize {
            let index_key = PropertyKey::Named(machine.intern_str(&index.to_string()));
            let value = machine.internal_get(source, &index_key, source)?;
            let key = proxy_key(machine, value)?;
            if !seen.insert(key.clone()) {
                return Err(type_error("Proxy ownKeys trap returned duplicate keys"));
            }
            let sym_root = key_root(&key);
            if sym_root != Value::UNDEFINED {
                machine.append_native_root(root_depth, sym_root);
            }
            keys.push(key);
        }
        Ok(keys)
    })
}

pub(crate) fn get_prototype_of<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
) -> Result<Option<Value>, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    machine.with_native_roots(&[proxy, target, handler], |machine| {
        let Some(trap) = get_method(machine, handler, "getPrototypeOf")? else {
            return machine.internal_get_prototype_of(target);
        };
        let raw_result = machine.with_native_roots(&[trap], |machine| {
            machine.call_value(trap, handler, &[target])
        })?;
        let result = if matches!(raw_result.decode(), Some(Decoded::Null)) {
            None
        } else if machine.is_object(raw_result) {
            Some(raw_result)
        } else {
            return Err(type_error(
                "Proxy getPrototypeOf trap returned invalid prototype",
            ));
        };
        machine.with_native_roots(&[raw_result], |machine| {
            if machine.internal_is_extensible(target)? {
                return Ok(result);
            }
            if machine.internal_get_prototype_of(target)? != result {
                return Err(type_error("Proxy getPrototypeOf violated target invariant"));
            }
            Ok(result)
        })
    })
}

pub(crate) fn set_prototype_of<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    prototype: Option<Value>,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let prototype_value = prototype.unwrap_or(Value::NULL);
    machine.with_native_roots(&[proxy, target, handler, prototype_value], |machine| {
        let Some(trap) = get_method(machine, handler, "setPrototypeOf")? else {
            return machine.internal_set_prototype_of(target, prototype);
        };
        let result = machine.with_native_roots(&[trap], |machine| {
            machine.call_value(trap, handler, &[target, prototype_value])
        })?;
        if !machine.to_boolean(result) {
            return Ok(false);
        }
        if !machine.internal_is_extensible(target)?
            && machine.internal_get_prototype_of(target)? != prototype
        {
            return Err(type_error("Proxy setPrototypeOf violated target invariant"));
        }
        Ok(true)
    })
}

pub(crate) fn is_extensible<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    machine.with_native_roots(&[proxy, target, handler], |machine| {
        let Some(trap) = get_method(machine, handler, "isExtensible")? else {
            return machine.internal_is_extensible(target);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            machine.call_value(trap, handler, &[target])
        })?;
        let trap_result = machine.to_boolean(trap_result);
        if trap_result != machine.internal_is_extensible(target)? {
            return Err(type_error("Proxy isExtensible contradicted target"));
        }
        Ok(trap_result)
    })
}

pub(crate) fn prevent_extensions<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    machine.with_native_roots(&[proxy, target, handler], |machine| {
        let Some(trap) = get_method(machine, handler, "preventExtensions")? else {
            return machine.internal_prevent_extensions(target);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            machine.call_value(trap, handler, &[target])
        })?;
        let trap_result = machine.to_boolean(trap_result);
        if trap_result && machine.internal_is_extensible(target)? {
            return Err(type_error("Proxy preventExtensions left target extensible"));
        }
        Ok(trap_result)
    })
}

pub(crate) fn get_own_property<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: &PropertyKey,
) -> Result<Option<PropertyDescriptor>, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(key);
    machine.with_native_roots(&[proxy, target, handler, key_sym], |machine| {
        let Some(trap) = get_method(machine, handler, "getOwnPropertyDescriptor")? else {
            return machine.internal_get_own_property(target, key);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            let key_value = key_value(machine, key)?;
            machine.with_native_roots(&[key_value], |machine| {
                machine.call_value(trap, handler, &[target, key_value])
            })
        })?;
        if trap_result != Value::UNDEFINED && !machine.is_object(trap_result) {
            return Err(type_error(
                "Proxy getOwnPropertyDescriptor trap returned invalid value",
            ));
        }
        machine.with_native_roots(&[trap_result], |machine| {
            let target_descriptor = machine.internal_get_own_property(target, key)?;
            if trap_result == Value::UNDEFINED {
                let Some(target_descriptor) = target_descriptor else {
                    return Ok(None);
                };
                let td_roots = descriptor_roots(Some(target_descriptor));
                return machine.with_native_roots(&td_roots, |machine| {
                    if target_descriptor.configurable == Some(false)
                        || !machine.internal_is_extensible(target)?
                    {
                        return Err(type_error(
                            "Proxy getOwnPropertyDescriptor hid a fixed property",
                        ));
                    }
                    Ok(None)
                });
            }
            let td_roots = descriptor_roots(target_descriptor);
            machine.with_native_roots(&td_roots, |machine| {
                let extensible = machine.internal_is_extensible(target)?;
                let result_descriptor =
                    complete_property_descriptor(to_property_descriptor(machine, trap_result)?);
                if !is_compatible_property_descriptor(
                    machine,
                    extensible,
                    result_descriptor,
                    target_descriptor.as_ref(),
                ) {
                    return Err(type_error(
                        "Proxy getOwnPropertyDescriptor returned incompatible descriptor",
                    ));
                }
                if result_descriptor.configurable == Some(false) {
                    let Some(target_descriptor) = target_descriptor.as_ref() else {
                        return Err(type_error("Proxy reported a new non-configurable property"));
                    };
                    if target_descriptor.configurable == Some(true) {
                        return Err(type_error("Proxy reported a new non-configurable property"));
                    }
                    if result_descriptor.writable == Some(false)
                        && target_descriptor.writable == Some(true)
                    {
                        return Err(type_error(
                            "Proxy reported non-writable for writable non-configurable property",
                        ));
                    }
                }
                Ok(Some(result_descriptor))
            })
        })
    })
}

pub(crate) fn define_own_property<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: PropertyKey,
    descriptor: PropertyDescriptor,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(&key);
    let desc_roots = descriptor_roots(Some(descriptor));
    let base_roots = [
        proxy,
        target,
        handler,
        key_sym,
        desc_roots[0],
        desc_roots[1],
        desc_roots[2],
    ];
    machine.with_native_roots(&base_roots, |machine| {
        let Some(trap) = get_method(machine, handler, "defineProperty")? else {
            return machine.internal_define_own_property(target, key, descriptor);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            let key_value = key_value(machine, &key)?;
            machine.with_native_roots(&[key_value], |machine| {
                let descriptor_object = from_property_descriptor(machine, Some(descriptor))?;
                machine.with_native_roots(&[descriptor_object], |machine| {
                    machine.call_value(trap, handler, &[target, key_value, descriptor_object])
                })
            })
        })?;
        let trap_result = machine.to_boolean(trap_result);
        if !trap_result {
            return Ok(false);
        }
        let target_descriptor = machine.internal_get_own_property(target, &key)?;
        let td_roots = descriptor_roots(target_descriptor);
        let extensible = machine
            .with_native_roots(&td_roots, |machine| machine.internal_is_extensible(target))?;
        let setting_config_false = descriptor.configurable == Some(false);
        match target_descriptor.as_ref() {
            None if !extensible => {
                return Err(type_error(
                    "Proxy defineProperty added property to fixed target",
                ));
            }
            None if setting_config_false => {
                return Err(type_error(
                    "Proxy defineProperty invented non-configurable property",
                ));
            }
            Some(current)
                if !is_compatible_property_descriptor(
                    machine,
                    extensible,
                    descriptor,
                    Some(current),
                ) =>
            {
                return Err(type_error(
                    "Proxy defineProperty accepted incompatible descriptor",
                ));
            }
            Some(current) if setting_config_false && current.configurable == Some(true) => {
                return Err(type_error(
                    "Proxy defineProperty fixed configurable target property",
                ));
            }
            Some(current)
                if current.configurable == Some(false)
                    && current.writable == Some(true)
                    && descriptor.writable == Some(false) =>
            {
                return Err(type_error(
                    "Proxy defineProperty reported writable property as non-writable",
                ));
            }
            _ => {}
        }
        Ok(true)
    })
}

pub(crate) fn has_property<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: &PropertyKey,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(key);
    machine.with_native_roots(&[proxy, target, handler, key_sym], |machine| {
        let Some(trap) = get_method(machine, handler, "has")? else {
            return machine.internal_has_property(target, key);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            let key_value = key_value(machine, key)?;
            machine.with_native_roots(&[key_value], |machine| {
                machine.call_value(trap, handler, &[target, key_value])
            })
        })?;
        let trap_result = machine.to_boolean(trap_result);
        if trap_result {
            return Ok(true);
        }
        if let Some(target_descriptor) = machine.internal_get_own_property(target, key)?
            && (target_descriptor.configurable == Some(false)
                || !machine.internal_is_extensible(target)?)
        {
            return Err(type_error("Proxy has trap hid a fixed property"));
        }
        Ok(false)
    })
}

pub(crate) fn get<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: &PropertyKey,
    receiver: Value,
) -> Result<Value, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(key);
    machine.with_native_roots(&[proxy, target, handler, receiver, key_sym], |machine| {
        let Some(trap) = get_method(machine, handler, "get")? else {
            return machine.internal_get(target, key, receiver);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            let key_value = key_value(machine, key)?;
            machine.with_native_roots(&[key_value], |machine| {
                machine.call_value(trap, handler, &[target, key_value, receiver])
            })
        })?;
        machine.with_native_roots(&[trap_result], |machine| {
            if let Some(target_descriptor) = machine.internal_get_own_property(target, key)? {
                if target_descriptor.configurable == Some(false)
                    && target_descriptor.writable == Some(false)
                    && !is_compatible_property_descriptor(
                        machine,
                        true,
                        PropertyDescriptor {
                            value: Some(trap_result),
                            ..PropertyDescriptor::default()
                        },
                        Some(&target_descriptor),
                    )
                {
                    return Err(type_error(
                        "Proxy get trap changed frozen data property value",
                    ));
                }
                if target_descriptor.configurable == Some(false)
                    && target_descriptor.is_accessor()
                    && target_descriptor.getter == Some(Value::UNDEFINED)
                    && trap_result != Value::UNDEFINED
                {
                    return Err(type_error(
                        "Proxy get trap supplied value for getterless property",
                    ));
                }
            }
            Ok(trap_result)
        })
    })
}

pub(crate) fn set<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: PropertyKey,
    value: Value,
    receiver: Value,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(&key);
    machine.with_native_roots(
        &[proxy, target, handler, value, receiver, key_sym],
        |machine| {
            let Some(trap) = get_method(machine, handler, "set")? else {
                return machine.internal_set(target, key, value, receiver);
            };
            let trap_result = machine.with_native_roots(&[trap], |machine| {
                let key_value = key_value(machine, &key)?;
                machine.with_native_roots(&[key_value], |machine| {
                    machine.call_value(trap, handler, &[target, key_value, value, receiver])
                })
            })?;
            let trap_result = machine.to_boolean(trap_result);
            if !trap_result {
                return Ok(false);
            }
            if let Some(target_descriptor) = machine.internal_get_own_property(target, &key)?
                && target_descriptor.configurable == Some(false)
            {
                if target_descriptor.writable == Some(false)
                    && !is_compatible_property_descriptor(
                        machine,
                        true,
                        PropertyDescriptor {
                            value: Some(value),
                            ..PropertyDescriptor::default()
                        },
                        Some(&target_descriptor),
                    )
                {
                    return Err(type_error(
                        "Proxy set trap changed frozen data property value",
                    ));
                }
                if target_descriptor.is_accessor()
                    && target_descriptor.setter == Some(Value::UNDEFINED)
                {
                    return Err(type_error("Proxy set trap accepted setterless property"));
                }
            }
            Ok(true)
        },
    )
}

pub(crate) fn delete<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    key: &PropertyKey,
) -> Result<bool, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    let key_sym = key_root(key);
    machine.with_native_roots(&[proxy, target, handler, key_sym], |machine| {
        let Some(trap) = get_method(machine, handler, "deleteProperty")? else {
            return machine.internal_delete(target, key);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            let key_value = key_value(machine, key)?;
            machine.with_native_roots(&[key_value], |machine| {
                machine.call_value(trap, handler, &[target, key_value])
            })
        })?;
        let trap_result = machine.to_boolean(trap_result);
        if !trap_result {
            return Ok(false);
        }
        if let Some(target_descriptor) = machine.internal_get_own_property(target, key)?
            && (target_descriptor.configurable == Some(false)
                || !machine.internal_is_extensible(target)?)
        {
            return Err(type_error("Proxy deleteProperty trap hid a fixed property"));
        }
        Ok(true)
    })
}

pub(crate) fn own_property_keys<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
) -> Result<Vec<PropertyKey>, EvalFailure> {
    let (target, handler) = live(machine, proxy)?;
    machine.with_native_roots(&[proxy, target, handler], |machine| {
        let Some(trap) = get_method(machine, handler, "ownKeys")? else {
            return machine.internal_own_property_keys(target);
        };
        let trap_result = machine.with_native_roots(&[trap], |machine| {
            machine.call_value(trap, handler, &[target])
        })?;
        let trap_keys = machine.with_native_roots(&[trap_result], |machine| {
            trap_property_key_list(machine, trap_result)
        })?;
        let trap_key_roots: Vec<Value> = trap_keys
            .iter()
            .map(key_root)
            .filter(|root| *root != Value::UNDEFINED)
            .collect();
        machine.with_native_roots(&trap_key_roots, |machine| {
            let extensible = machine.internal_is_extensible(target)?;
            let target_keys = machine.internal_own_property_keys(target)?;
            let target_key_roots: Vec<Value> = target_keys
                .iter()
                .map(key_root)
                .filter(|root| *root != Value::UNDEFINED)
                .collect();
            machine.with_native_roots(&target_key_roots, |machine| {
                let trap_set: BTreeSet<_> = trap_keys.iter().cloned().collect();
                for key in &target_keys {
                    let descriptor = machine.internal_get_own_property(target, key)?;
                    if descriptor
                        .as_ref()
                        .is_some_and(|descriptor| descriptor.configurable == Some(false))
                        && !trap_set.contains(key)
                    {
                        return Err(type_error(
                            "Proxy ownKeys omitted non-configurable property",
                        ));
                    }
                }
                if !extensible {
                    let target_set: BTreeSet<_> = target_keys.into_iter().collect();
                    if trap_set != target_set {
                        return Err(type_error("Proxy ownKeys disagreed with fixed target keys"));
                    }
                }
                Ok(trap_keys)
            })
        })
    })
}

pub(crate) fn call<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    this_argument: Value,
    arguments: &[Value],
) -> Result<Value, EvalFailure> {
    let proxy_record = record(machine, proxy)?;
    if !proxy_record.is_callable() {
        return Err(type_error("Proxy target is not callable"));
    }
    let (target, handler) = proxy_record.live()?;
    let mut roots = Vec::with_capacity(4 + arguments.len());
    roots.extend_from_slice(&[proxy, target, handler, this_argument]);
    roots.extend_from_slice(arguments);
    machine.with_native_roots(&roots, |machine| {
        let Some(trap) = get_method(machine, handler, "apply")? else {
            return machine.call_value(target, this_argument, arguments);
        };
        machine.with_native_roots(&[trap], |machine| {
            let argument_array = allocate_array(machine, arguments.to_vec())?;
            machine.with_native_roots(&[argument_array], |machine| {
                machine.call_value(trap, handler, &[target, this_argument, argument_array])
            })
        })
    })
}

pub(crate) fn construct<H: Host>(
    machine: &mut Machine<'_, H>,
    proxy: Value,
    arguments: &[Value],
    new_target: Value,
) -> Result<Value, EvalFailure> {
    let proxy_record = record(machine, proxy)?;
    if !proxy_record.is_constructor() {
        return Err(type_error("Proxy target is not a constructor"));
    }
    let (target, handler) = proxy_record.live()?;
    let mut roots = Vec::with_capacity(4 + arguments.len());
    roots.extend_from_slice(&[proxy, target, handler, new_target]);
    roots.extend_from_slice(arguments);
    machine.with_native_roots(&roots, |machine| {
        let Some(trap) = get_method(machine, handler, "construct")? else {
            return machine.internal_construct(target, arguments, new_target);
        };
        machine.with_native_roots(&[trap], |machine| {
            let argument_array = allocate_array(machine, arguments.to_vec())?;
            let result = machine.with_native_roots(&[argument_array], |machine| {
                machine.call_value(trap, handler, &[target, argument_array, new_target])
            })?;
            if !machine.is_object(result) {
                return Err(type_error("Proxy construct trap returned a non-object"));
            }
            Ok(result)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builtins::test_support::{TestHost, blank_program, ordinary_object};
    use crate::intrinsics::{BuiltinDef, BuiltinHandler, native_function};
    use crate::{Limits, ThrowOrigin};

    fn with_machine(test: impl FnOnce(&mut Machine<'_, TestHost>)) {
        let program = blank_program("<proxy-test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        test(&mut machine);
    }

    fn native(
        machine: &mut Machine<'_, TestHost>,
        name: &'static str,
        length: u32,
        handler: BuiltinHandler<TestHost>,
    ) -> Value {
        let id = machine
            .intrinsics
            .builtins
            .register_constructor(BuiltinDef {
                name,
                length,
                handler,
            });
        native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            id,
            name,
            length,
        )
    }

    fn is_type_error<T>(result: Result<T, EvalFailure>) -> bool {
        matches!(
            result,
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
        )
    }

    fn return_two(
        _: &mut Machine<'_, TestHost>,
        _: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(Value::int32(2)))
    }

    fn return_true(
        _: &mut Machine<'_, TestHost>,
        _: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(Value::TRUE))
    }

    fn return_result(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(
            machine.get_named_property(this, "result")?,
        ))
    }

    fn abrupt(
        _: &mut Machine<'_, TestHost>,
        _: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Err(type_error("abrupt Proxy trap getter"))
    }

    fn receiver_get(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        args: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.set_data_property(this, "seenReceiver", args[2])?;
        Ok(BuiltinOutcome::Value(Value::int32(9)))
    }

    fn receiver_set(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        args: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.set_data_property(this, "seenReceiver", args[3])?;
        Ok(BuiltinOutcome::Value(Value::TRUE))
    }

    fn apply_trap(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        args: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.set_data_property(this, "seenThis", args[1])?;
        machine.set_data_property(this, "seenArgs", args[2])?;
        Ok(BuiltinOutcome::Value(Value::int32(77)))
    }

    fn construct_trap(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        args: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        machine.set_data_property(this, "seenArgs", args[1])?;
        machine.set_data_property(this, "seenNewTarget", args[2])?;
        Ok(BuiltinOutcome::Value(
            machine.get_named_property(this, "result")?,
        ))
    }

    fn inert_callable(
        _: &mut Machine<'_, TestHost>,
        _: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        Ok(BuiltinOutcome::Value(Value::UNDEFINED))
    }

    #[test]
    fn constructor_is_new_only_and_revokers_are_independent() {
        with_machine(|machine| {
            let constructor = machine.intrinsics.global("Proxy").unwrap();
            let target_a = ordinary_object(machine);
            let target_b = ordinary_object(machine);
            let handler_a = ordinary_object(machine);
            let handler_b = ordinary_object(machine);
            assert!(is_type_error(machine.call_value(
                constructor,
                Value::UNDEFINED,
                &[target_a, handler_a],
            )));
            let constructed = machine
                .construct_value(constructor, &[target_a, handler_a])
                .unwrap();
            assert!(machine.is_object(constructed));

            let revocable = machine
                .get_named_property(constructor, "revocable")
                .unwrap();
            let result_a = machine
                .call_value(revocable, constructor, &[target_a, handler_a])
                .unwrap();
            let result_b = machine
                .call_value(revocable, constructor, &[target_b, handler_b])
                .unwrap();
            let proxy_a = machine.get_named_property(result_a, "proxy").unwrap();
            let proxy_b = machine.get_named_property(result_b, "proxy").unwrap();
            let revoker_a = machine.get_named_property(result_a, "revoke").unwrap();
            let revoker_b = machine.get_named_property(result_b, "revoke").unwrap();
            assert_eq!(
                machine
                    .call_value(revoker_a, Value::UNDEFINED, &[])
                    .unwrap(),
                Value::UNDEFINED
            );
            assert_eq!(
                machine
                    .call_value(revoker_a, Value::UNDEFINED, &[])
                    .unwrap(),
                Value::UNDEFINED
            );
            let __key_x_2 = PropertyKey::Named(machine.intern_str("x"));
            assert!(is_type_error(get(machine, proxy_a, &__key_x_2, proxy_a,)));
            let __key_x_3 = PropertyKey::Named(machine.intern_str("x"));
            assert_eq!(
                get(machine, proxy_b, &__key_x_3, proxy_b).unwrap(),
                Value::UNDEFINED
            );
            assert_eq!(
                machine
                    .call_value(revoker_b, Value::UNDEFINED, &[])
                    .unwrap(),
                Value::UNDEFINED
            );
            let __key_x_4 = PropertyKey::Named(machine.intern_str("x"));
            assert!(is_type_error(get(machine, proxy_b, &__key_x_4, proxy_b,)));
        });
    }

    #[test]
    fn every_internal_method_rejects_revoked_proxy() {
        with_machine(|machine| {
            let target = native(machine, "target", 0, inert_callable);
            let handler = ordinary_object(machine);
            let proxy = create(machine, target, handler).unwrap();
            let revoker = proxy_revoker(machine, proxy).unwrap();
            call_revoker(machine, revoker).unwrap();
            let x = PropertyKey::Named(machine.intern_str("x"));
            let descriptor = PropertyDescriptor::default();

            assert!(is_type_error(get_prototype_of(machine, proxy)));
            assert!(is_type_error(set_prototype_of(machine, proxy, None)));
            assert!(is_type_error(is_extensible(machine, proxy)));
            assert!(is_type_error(prevent_extensions(machine, proxy)));
            assert!(is_type_error(get_own_property(machine, proxy, &x)));
            assert!(is_type_error(define_own_property(
                machine,
                proxy,
                x.clone(),
                descriptor
            )));
            assert!(is_type_error(has_property(machine, proxy, &x)));
            assert!(is_type_error(get(machine, proxy, &x, proxy)));
            assert!(is_type_error(set(
                machine,
                proxy,
                x.clone(),
                Value::int32(1),
                proxy
            )));
            assert!(is_type_error(delete(machine, proxy, &x)));
            assert!(is_type_error(own_property_keys(machine, proxy)));
            assert!(is_type_error(call(machine, proxy, Value::UNDEFINED, &[])));
            assert!(is_type_error(construct(machine, proxy, &[], proxy)));
        });
    }

    #[test]
    fn frozen_data_and_setterless_invariants_are_enforced() {
        with_machine(|machine| {
            let target = ordinary_object(machine);
            let __key_x_5 = PropertyKey::Named(machine.intern_str("x"));
            machine
                .define_descriptor(
                    target,
                    __key_x_5,
                    Property::Data {
                        value: Value::int32(1),
                        writable: false,
                        enumerable: true,
                        configurable: false,
                    },
                )
                .unwrap();
            let __key_y_6 = PropertyKey::Named(machine.intern_str("y"));
            machine
                .define_descriptor(
                    target,
                    __key_y_6,
                    Property::Accessor {
                        getter: None,
                        setter: None,
                        enumerable: true,
                        configurable: false,
                    },
                )
                .unwrap();
            let handler = ordinary_object(machine);
            let get_trap = native(machine, "get trap", 3, return_two);
            let set_trap = native(machine, "set trap", 4, return_true);
            machine.set_data_property(handler, "get", get_trap).unwrap();
            machine.set_data_property(handler, "set", set_trap).unwrap();
            let proxy = create(machine, target, handler).unwrap();

            let __key_x_7 = PropertyKey::Named(machine.intern_str("x"));
            assert!(is_type_error(get(machine, proxy, &__key_x_7, proxy)));
            let __key_x_8 = PropertyKey::Named(machine.intern_str("x"));
            assert!(is_type_error(set(
                machine,
                proxy,
                __key_x_8,
                Value::int32(2),
                proxy,
            )));
            let __key_y_9 = PropertyKey::Named(machine.intern_str("y"));
            assert!(is_type_error(get(machine, proxy, &__key_y_9, proxy)));
            let __key_y_10 = PropertyKey::Named(machine.intern_str("y"));
            assert!(is_type_error(set(
                machine,
                proxy,
                __key_y_10,
                Value::int32(1),
                proxy,
            )));
        });
    }

    #[test]
    fn own_keys_rejects_duplicates_missing_fixed_and_extra_fixed_keys() {
        with_machine(|machine| {
            let target = ordinary_object(machine);
            let __key_fixed_11 = PropertyKey::Named(machine.intern_str("fixed"));
            machine
                .define_descriptor(
                    target,
                    __key_fixed_11,
                    Property::Data {
                        value: Value::int32(1),
                        writable: true,
                        enumerable: true,
                        configurable: false,
                    },
                )
                .unwrap();
            let handler = ordinary_object(machine);
            let trap = native(machine, "ownKeys trap", 1, return_result);
            machine.set_data_property(handler, "ownKeys", trap).unwrap();
            let proxy = create(machine, target, handler).unwrap();

            let fixed_a = allocate_string(machine, EcmaString::encode("fixed")).unwrap();
            let fixed_b = allocate_string(machine, EcmaString::encode("fixed")).unwrap();
            let duplicate = allocate_array(machine, vec![fixed_a, fixed_b]).unwrap();
            machine
                .set_data_property(handler, "result", duplicate)
                .unwrap();
            assert!(is_type_error(own_property_keys(machine, proxy)));

            let missing = allocate_array(machine, vec![]).unwrap();
            machine
                .set_data_property(handler, "result", missing)
                .unwrap();
            assert!(is_type_error(own_property_keys(machine, proxy)));

            machine.internal_prevent_extensions(target).unwrap();
            let fixed = allocate_string(machine, EcmaString::encode("fixed")).unwrap();
            let extra = allocate_string(machine, EcmaString::encode("extra")).unwrap();
            let extra_result = allocate_array(machine, vec![fixed, extra]).unwrap();
            machine
                .set_data_property(handler, "result", extra_result)
                .unwrap();
            assert!(is_type_error(own_property_keys(machine, proxy)));
        });
    }

    #[test]
    fn get_and_set_forward_the_original_receiver() {
        with_machine(|machine| {
            let target = ordinary_object(machine);
            let handler = ordinary_object(machine);
            let get_trap = native(machine, "receiver get", 3, receiver_get);
            let set_trap = native(machine, "receiver set", 4, receiver_set);
            machine.set_data_property(handler, "get", get_trap).unwrap();
            machine.set_data_property(handler, "set", set_trap).unwrap();
            let proxy = create(machine, target, handler).unwrap();
            let receiver = ordinary_object(machine);

            let __key_x_12 = PropertyKey::Named(machine.intern_str("x"));
            assert_eq!(
                get(machine, proxy, &__key_x_12, receiver).unwrap(),
                Value::int32(9)
            );
            assert_eq!(
                machine.get_named_property(handler, "seenReceiver").unwrap(),
                receiver
            );
            let __key_x_13 = PropertyKey::Named(machine.intern_str("x"));
            assert!(set(machine, proxy, __key_x_13, Value::int32(4), receiver).unwrap());
            assert_eq!(
                machine.get_named_property(handler, "seenReceiver").unwrap(),
                receiver
            );
        });
    }

    #[test]
    fn apply_and_construct_preserve_argument_and_new_target_identity() {
        with_machine(|machine| {
            let target = native(machine, "callable target", 0, inert_callable);
            let handler = ordinary_object(machine);
            let apply = native(machine, "apply trap", 3, apply_trap);
            let construct_method = native(machine, "construct trap", 3, construct_trap);
            let result_object = ordinary_object(machine);
            machine.set_data_property(handler, "apply", apply).unwrap();
            machine
                .set_data_property(handler, "construct", construct_method)
                .unwrap();
            machine
                .set_data_property(handler, "result", result_object)
                .unwrap();
            let proxy = create(machine, target, handler).unwrap();
            let this_argument = ordinary_object(machine);

            assert_eq!(
                call(machine, proxy, this_argument, &[Value::int32(3)]).unwrap(),
                Value::int32(77)
            );
            assert_eq!(
                machine.get_named_property(handler, "seenThis").unwrap(),
                this_argument
            );
            let apply_args = machine.get_named_property(handler, "seenArgs").unwrap();
            assert_eq!(
                machine.array_elements(apply_args).unwrap().unwrap(),
                vec![Value::int32(3)]
            );

            assert_eq!(
                construct(machine, proxy, &[Value::int32(5)], target).unwrap(),
                result_object
            );
            assert_eq!(
                machine
                    .get_named_property(handler, "seenNewTarget")
                    .unwrap(),
                target
            );
            let construct_args = machine.get_named_property(handler, "seenArgs").unwrap();
            assert_eq!(
                machine.array_elements(construct_args).unwrap().unwrap(),
                vec![Value::int32(5)]
            );
        });
    }

    #[test]
    fn abrupt_trap_getter_propagates_before_target_observation() {
        with_machine(|machine| {
            let target = ordinary_object(machine);
            let handler = ordinary_object(machine);
            let getter = native(machine, "abrupt getter", 0, abrupt);
            let __key_get_14 = PropertyKey::Named(machine.intern_str("get"));
            machine
                .define_descriptor(
                    handler,
                    __key_get_14,
                    Property::Accessor {
                        getter: Some(getter),
                        setter: None,
                        enumerable: true,
                        configurable: true,
                    },
                )
                .unwrap();
            let proxy = create(machine, target, handler).unwrap();
            let __key_x_15 = PropertyKey::Named(machine.intern_str("x"));
            assert!(matches!(
                get(machine, proxy, &__key_x_15, proxy),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "abrupt Proxy trap getter"
                }))
            ));
        });
    }

    fn churn_gc(machine: &mut Machine<'_, TestHost>) {
        machine.collect_garbage();
        for i in 0..32 {
            let filler = ordinary_object(machine);
            machine
                .set_data_property(filler, "noise", Value::int32(i))
                .unwrap();
        }
        machine.collect_garbage();
    }

    fn revoke_and_gc_return_result(
        machine: &mut Machine<'_, TestHost>,
        this: Value,
        _: &[Value],
        _: bool,
    ) -> Result<BuiltinOutcome, EvalFailure> {
        let revoker = machine.get_named_property(this, "revoker")?;
        let result = machine.get_named_property(this, "result")?;
        machine.set_data_property(this, "revoker", Value::UNDEFINED)?;
        machine.set_data_property(this, "result", Value::UNDEFINED)?;
        if revoker != Value::UNDEFINED {
            call_revoker(machine, revoker)?;
        }
        machine.with_native_roots(&[result], |machine| {
            churn_gc(machine);
            Ok(BuiltinOutcome::Value(result))
        })
    }

    #[test]
    fn in_trap_revocation_and_forced_gc_preserve_target_invariants() {
        // 1. get: revokes proxy inside trap, sweeps unreferenced target if unrooted,
        // and must still enforce the frozen data property invariant on target.
        with_machine(|machine| {
            let trap = native(machine, "revoke_get", 3, revoke_and_gc_return_result);
            let proxy = {
                let target = ordinary_object(machine);
                let key = PropertyKey::Named(machine.intern_str("x"));
                machine
                    .define_descriptor(
                        target,
                        key,
                        Property::Data {
                            value: Value::int32(1),
                            writable: false,
                            enumerable: true,
                            configurable: false,
                        },
                    )
                    .unwrap();
                let handler = ordinary_object(machine);
                machine.set_data_property(handler, "get", trap).unwrap();
                machine
                    .set_data_property(handler, "result", Value::int32(99))
                    .unwrap();
                let proxy = create(machine, target, handler).unwrap();
                let revoker = proxy_revoker(machine, proxy).unwrap();
                machine
                    .set_data_property(handler, "revoker", revoker)
                    .unwrap();
                proxy
            };
            let key = PropertyKey::Named(machine.intern_str("x"));
            assert!(is_type_error(get(machine, proxy, &key, proxy)));
        });

        // 2. set, has, deleteProperty, isExtensible, preventExtensions, getPrototypeOf,
        // setPrototypeOf, getOwnPropertyDescriptor, defineProperty, ownKeys:
        with_machine(|machine| {
            let trap = native(machine, "revoke_bool", 4, revoke_and_gc_return_result);
            let proxy = {
                let target = ordinary_object(machine);
                let key = PropertyKey::Named(machine.intern_str("fixed"));
                machine
                    .define_descriptor(
                        target,
                        key,
                        Property::Data {
                            value: Value::int32(7),
                            writable: false,
                            enumerable: true,
                            configurable: false,
                        },
                    )
                    .unwrap();
                machine.internal_prevent_extensions(target).unwrap();
                let handler = ordinary_object(machine);
                machine.set_data_property(handler, "set", trap).unwrap();
                machine
                    .set_data_property(handler, "result", Value::TRUE)
                    .unwrap();
                let proxy = create(machine, target, handler).unwrap();
                let revoker = proxy_revoker(machine, proxy).unwrap();
                machine
                    .set_data_property(handler, "revoker", revoker)
                    .unwrap();
                proxy
            };
            let key = PropertyKey::Named(machine.intern_str("fixed"));
            assert!(is_type_error(set(
                machine,
                proxy,
                key,
                Value::int32(8),
                proxy
            )));
        });

        with_machine(|machine| {
            let trap = native(machine, "revoke_own_keys", 1, revoke_and_gc_return_result);
            let proxy = {
                let target = ordinary_object(machine);
                let key = PropertyKey::Named(machine.intern_str("fixed"));
                machine
                    .define_descriptor(
                        target,
                        key,
                        Property::Data {
                            value: Value::int32(1),
                            writable: true,
                            enumerable: true,
                            configurable: false,
                        },
                    )
                    .unwrap();
                let handler = ordinary_object(machine);
                let empty = allocate_array(machine, Vec::new()).unwrap();
                machine.set_data_property(handler, "ownKeys", trap).unwrap();
                machine.set_data_property(handler, "result", empty).unwrap();
                let proxy = create(machine, target, handler).unwrap();
                let revoker = proxy_revoker(machine, proxy).unwrap();
                machine
                    .set_data_property(handler, "revoker", revoker)
                    .unwrap();
                proxy
            };
            assert!(is_type_error(own_property_keys(machine, proxy)));
        });

        // 3. apply and construct invoked directly with in_builtin == false (JIT/AOT path):
        with_machine(|machine| {
            let trap_getter = native(
                machine,
                "trap_getter",
                0,
                |machine, this, _, _| -> Result<BuiltinOutcome, EvalFailure> {
                    let fn_val = machine.get_named_property(this, "trapFn")?;
                    machine.with_native_roots(&[fn_val], |machine| {
                        churn_gc(machine);
                        Ok(BuiltinOutcome::Value(fn_val))
                    })
                },
            );
            let apply_fn = native(machine, "revoke_apply", 3, revoke_and_gc_return_result);
            let (proxy, arg_obj) = {
                let target = native(machine, "callable", 0, inert_callable);
                let handler = ordinary_object(machine);
                machine
                    .set_data_property(handler, "trapFn", apply_fn)
                    .unwrap();
                machine
                    .set_data_property(handler, "result", Value::int32(55))
                    .unwrap();
                let apply_key = PropertyKey::Named(machine.intern_str("apply"));
                machine
                    .define_descriptor(
                        handler,
                        apply_key,
                        Property::Accessor {
                            getter: Some(trap_getter),
                            setter: None,
                            enumerable: true,
                            configurable: true,
                        },
                    )
                    .unwrap();
                let proxy = create(machine, target, handler).unwrap();
                let revoker = proxy_revoker(machine, proxy).unwrap();
                machine
                    .set_data_property(handler, "revoker", revoker)
                    .unwrap();
                let arg_obj = ordinary_object(machine);
                (proxy, arg_obj)
            };
            assert_eq!(
                call(machine, proxy, Value::UNDEFINED, &[arg_obj]).unwrap(),
                Value::int32(55)
            );
        });
    }

    #[test]
    fn own_keys_roots_ephemeral_symbols_in_persistent_frame_and_scales_linearly() {
        // Ephemeral symbol at index 0 stays rooted when index 1 getter triggers GC,
        // and frame depth returns to baseline even on error or completion.
        with_machine(|machine| {
            let base_depth = machine.native_roots.len();
            let first_getter = native(
                machine,
                "first_sym_getter",
                0,
                |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
                    let sym_ctor = machine.intrinsics.global("Symbol").unwrap();
                    let sym = machine.call_value(sym_ctor, Value::UNDEFINED, &[])?;
                    Ok(BuiltinOutcome::Value(sym))
                },
            );
            let second_getter = native(
                machine,
                "second_sym_getter",
                0,
                |machine, _, _, _| -> Result<BuiltinOutcome, EvalFailure> {
                    churn_gc(machine);
                    let sym_ctor = machine.intrinsics.global("Symbol").unwrap();
                    let sym = machine.call_value(sym_ctor, Value::UNDEFINED, &[])?;
                    Ok(BuiltinOutcome::Value(sym))
                },
            );
            let list_obj = ordinary_object(machine);
            machine
                .set_data_property(list_obj, "length", Value::int32(2))
                .unwrap();
            for (idx, getter) in [("0", first_getter), ("1", second_getter)] {
                let k = PropertyKey::Named(machine.intern_str(idx));
                machine
                    .define_descriptor(
                        list_obj,
                        k,
                        Property::Accessor {
                            getter: Some(getter),
                            setter: None,
                            enumerable: true,
                            configurable: true,
                        },
                    )
                    .unwrap();
            }
            let target = ordinary_object(machine);
            let handler = ordinary_object(machine);
            let trap = native(machine, "own_keys_list", 1, return_result);
            machine.set_data_property(handler, "ownKeys", trap).unwrap();
            machine
                .set_data_property(handler, "result", list_obj)
                .unwrap();
            let proxy = create(machine, target, handler).unwrap();
            let keys = own_property_keys(machine, proxy).unwrap();
            assert_eq!(keys.len(), 2);
            assert!(keys.iter().all(|k| matches!(k, PropertyKey::Symbol(_))));
            assert_ne!(keys[0], keys[1]);
            for k in &keys {
                let v = key_value(machine, k).unwrap();
                let slot = machine.runtime_slot(v).unwrap().unwrap();
                assert!(matches!(machine.heap[slot], HeapEntry::Symbol { .. }));
            }
            assert_eq!(machine.native_roots.len(), base_depth);
        });

        // Large symbol array enumerates in linear time without quadratic root cloning.
        with_machine(|machine| {
            let sym_ctor = machine.intrinsics.global("Symbol").unwrap();
            let mut symbols = Vec::with_capacity(4_096);
            for _ in 0..4_096 {
                let sym = machine
                    .with_native_roots(&symbols, |machine| {
                        machine.call_value(sym_ctor, Value::UNDEFINED, &[])
                    })
                    .unwrap();
                symbols.push(sym);
            }
            let result_array = allocate_array(machine, symbols).unwrap();
            let target = ordinary_object(machine);
            let handler = ordinary_object(machine);
            let trap = native(machine, "own_keys_many_symbols", 1, return_result);
            machine.set_data_property(handler, "ownKeys", trap).unwrap();
            machine
                .set_data_property(handler, "result", result_array)
                .unwrap();
            let proxy = create(machine, target, handler).unwrap();
            let keys = own_property_keys(machine, proxy).unwrap();
            assert_eq!(keys.len(), 4_096);
        });
    }
}
