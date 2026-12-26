use super::*;

impl<'a, H: Host> Machine<'a, H> {
    // ---- canonical internal methods -------------------------------------
    //
    // Every user-observable property, prototype, and extensibility operation
    // enters through exactly one of these entries. Each keyed method carries a
    // head Proxy check wrapped by `with_proxy_dispatch`, so trapped AND
    // transparent forwarding is depth-charged; otherwise it runs the ordinary
    // core. `[[Call]]` is `call_value`, `[[Construct]]` is
    // `internal_construct`, `[[HasProperty]]` is `internal_has_property`, and
    // `[[Delete]]` is `internal_delete` (defined beside the dispatch in
    // lib.rs).

    /// `[[Get]]` — the single canonical property read.
    pub(crate) fn internal_get(
        &mut self,
        object: Value,
        key: &PropertyKey,
        receiver: Value,
    ) -> Result<Value, EvalFailure> {
        if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| proxy::get(machine, object, key, receiver));
        }
        let outcome = if let PropertyKey::Named(name) = key
            && self.atoms.is_ascii(*name)
        {
            self.resolve_get_atom(object, *name, receiver)?
        } else {
            self.resolve_get(object, key, receiver)?
        };
        match outcome {
            GetOutcome::Value(value) => Ok(value),
            GetOutcome::Text(text) => self
                .allocate(HeapEntry::String(text))
                .map_err(EvalFailure::Runtime),
            GetOutcome::Getter(getter) => self.call_value(getter, receiver, &[]),
        }
    }

    /// `[[Set]]` — the single canonical property write. Returns a boolean on
    /// every path; `false` is data, not an error. Throw-on-false belongs to
    /// the language operation, never here.
    pub(crate) fn internal_set(
        &mut self,
        object: Value,
        key: PropertyKey,
        value: Value,
        receiver: Value,
    ) -> Result<bool, EvalFailure> {
        if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(object) {
            return self
                .with_proxy_dispatch(|machine| proxy::set(machine, object, key, value, receiver));
        }
        self.resolve_set(object, key, value, receiver)
    }

    /// `[[GetOwnProperty]]` returning the transient descriptor record.
    pub(crate) fn internal_get_own_property(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<Option<property_descriptor::PropertyDescriptor>, EvalFailure> {
        if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(object) {
            return self
                .with_proxy_dispatch(|machine| proxy::get_own_property(machine, object, key));
        }
        Ok(self
            .own_descriptor(object, key)?
            .map(property_descriptor::descriptor_from_property))
    }

    /// `[[DefineOwnProperty]]` — OrdinaryDefineOwnProperty for non-proxy
    /// receivers, validating and applying through the single `define_descriptor`
    /// seam.
    pub(crate) fn internal_define_own_property(
        &mut self,
        object: Value,
        key: PropertyKey,
        descriptor: property_descriptor::PropertyDescriptor,
    ) -> Result<bool, EvalFailure> {
        if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| {
                proxy::define_own_property(machine, object, key, descriptor)
            });
        }
        if let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            if self.is_array_length_key(index, &key) {
                return self.array_define_length(index, descriptor);
            }
            if matches!(self.heap[index], HeapEntry::ProcessEnv { .. })
                && (descriptor.is_accessor()
                    || descriptor.value.is_none()
                    || descriptor.writable != Some(true)
                    || descriptor.enumerable != Some(true)
                    || descriptor.configurable != Some(true))
            {
                return Err(crate::host_objects::throw_coded_error(
                    self,
                    "TypeError",
                    "ERR_INVALID_OBJECT_DEFINE_PROPERTY",
                    "'process.env' only accepts a configurable, writable, and enumerable data descriptor",
                ));
            }
        }
        let current = self.own_descriptor(object, &key)?;
        let extensible = property_descriptor::is_extensible(self, object)?;
        property_descriptor::validate_and_apply_property_descriptor(
            self,
            Some((object, key)),
            extensible,
            descriptor,
            current,
        )
    }

    /// `[[GetPrototypeOf]]`.
    pub(crate) fn internal_get_prototype_of(
        &mut self,
        object: Value,
    ) -> Result<Option<Value>, EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| proxy::get_prototype_of(machine, object));
        }
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Ok(None);
        };
        self.prototype_index(index)?.map_or(Ok(None), |prototype| {
            let slot = u32::try_from(prototype + 1).map_err(|_| {
                EvalFailure::Throw(ThrowOrigin::RangeError {
                    operation: "prototype heap slot exceeds u32",
                })
            })?;
            Ok(Some(Value::heap_ref(
                bamts_native::SlotId::from_parts(crate::RUNTIME_HEAP_SEGMENT, slot)
                    .expect("runtime prototype slot is nonzero"),
            )))
        })
    }

    /// `[[SetPrototypeOf]]` — OrdinarySetPrototypeOf with the SameValue fast
    /// path, extensibility gate, and cycle guard.
    pub(crate) fn internal_set_prototype_of(
        &mut self,
        object: Value,
        prototype: Option<Value>,
    ) -> Result<bool, EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| {
                proxy::set_prototype_of(machine, object, prototype)
            });
        }
        let current = self
            .internal_get_prototype_of(object)?
            .unwrap_or(Value::NULL);
        let proposed = prototype.unwrap_or(Value::NULL);
        if self.same_value(proposed, current) {
            return Ok(true);
        }
        // %Object.prototype% is an immutable prototype exotic object.
        if object == self.intrinsics.object_prototype
            || !property_descriptor::is_extensible(self, object)?
        {
            return Ok(false);
        }
        // The cycle walk stops at a proxy, whose [[GetPrototypeOf]] is not ordinary.
        let mut node = proposed;
        while !matches!(node.decode(), Some(Decoded::Null)) && !self.heap_entry_is_proxy_value(node)
        {
            if node == object {
                return Ok(false);
            }
            match self.internal_get_prototype_of(node)? {
                Some(next) => node = next,
                None => break,
            }
        }
        self.set_prototype(object, proposed)?;
        Ok(true)
    }

    /// `[[IsExtensible]]`.
    pub(crate) fn internal_is_extensible(&mut self, object: Value) -> Result<bool, EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| proxy::is_extensible(machine, object));
        }
        property_descriptor::is_extensible(self, object)
    }

    /// `[[PreventExtensions]]`.
    pub(crate) fn internal_prevent_extensions(
        &mut self,
        object: Value,
    ) -> Result<bool, EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| proxy::prevent_extensions(machine, object));
        }
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        let extensible = match &mut self.heap[index] {
            HeapEntry::Object { extensible, .. }
            | HeapEntry::Generator { extensible, .. }
            | HeapEntry::AsyncGenerator { extensible, .. }
            | HeapEntry::AsyncFromSync { extensible, .. }
            | HeapEntry::Script { extensible, .. }
            | HeapEntry::Array { extensible, .. }
            | HeapEntry::Function { extensible, .. }
            | HeapEntry::NativeFunction { extensible, .. }
            | HeapEntry::RegExp { extensible, .. }
            | HeapEntry::Date { extensible, .. }
            | HeapEntry::Temporal { extensible, .. }
            | HeapEntry::Intl { extensible, .. }
            | HeapEntry::BuiltinIterator { extensible, .. }
            | HeapEntry::Collection { extensible, .. }
            | HeapEntry::TypedArray { extensible, .. }
            | HeapEntry::ArrayBuffer { extensible, .. }
            | HeapEntry::SharedArrayBuffer { extensible, .. }
            | HeapEntry::DataView { extensible, .. }
            | HeapEntry::Promise { extensible, .. }
            | HeapEntry::WeakRef { extensible, .. }
            | HeapEntry::FinalizationRegistry { extensible, .. }
            | HeapEntry::DisposableStack { extensible, .. }
            | HeapEntry::ProxyRevoker { extensible, .. }
            | HeapEntry::Timeout { extensible, .. } => extensible,
            HeapEntry::ModuleNamespace { .. }
            | HeapEntry::ExternalModuleNamespace { .. }
            | HeapEntry::Iterator { .. } => return Ok(true),
            _ => return Ok(false),
        };
        *extensible = false;
        Ok(true)
    }

    /// `[[OwnPropertyKeys]]` — integer indices ascending, then strings in
    /// insertion order, then symbols in insertion order; proxies dispatch the
    /// ownKeys trap and preserve its order verbatim.
    pub(crate) fn internal_own_property_keys(
        &mut self,
        object: Value,
    ) -> Result<Vec<PropertyKey>, EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| proxy::own_property_keys(machine, object));
        }
        // The string-exotic virtual-index merge lives in the ordinary core so
        // trap order stays verbatim for proxies.
        object_statics::own_keys(self, object)
    }
    pub(super) fn call_truthy(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) -> Result<bool, EvalFailure> {
        let result = self.call_callback(callee, this_value, arguments)?;
        Ok(self.to_boolean(result))
    }
    #[cfg(test)]
    pub(super) fn mark_frozen(&mut self, value: Value) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(());
        };
        let (properties, extensible) = match &mut self.heap[index] {
            HeapEntry::Object {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Array {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Function {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Script {
                properties,
                extensible,
                ..
            }
            | HeapEntry::NativeFunction {
                properties,
                extensible,
                ..
            }
            | HeapEntry::RegExp {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Date {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Temporal {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Intl {
                properties,
                extensible,
                ..
            }
            | HeapEntry::BuiltinIterator {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Collection {
                properties,
                extensible,
                ..
            }
            | HeapEntry::TypedArray {
                properties,
                extensible,
                ..
            }
            | HeapEntry::ArrayBuffer {
                properties,
                extensible,
                ..
            }
            | HeapEntry::SharedArrayBuffer {
                properties,
                extensible,
                ..
            }
            | HeapEntry::DataView {
                properties,
                extensible,
                ..
            }
            | HeapEntry::WeakRef {
                properties,
                extensible,
                ..
            }
            | HeapEntry::FinalizationRegistry {
                properties,
                extensible,
                ..
            }
            | HeapEntry::DisposableStack {
                properties,
                extensible,
                ..
            }
            | HeapEntry::ProxyRevoker {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Timeout {
                properties,
                extensible,
                ..
            } => (properties, extensible),
            HeapEntry::ProcessEnv { extensible, .. } => {
                *extensible = false;
                return Ok(());
            }
            _ => return Ok(()),
        };
        *extensible = false;
        properties.for_each_property_mut(|property| match property {
            Property::Data {
                writable,
                configurable,
                ..
            } => {
                *writable = false;
                *configurable = false;
            }
            Property::Accessor { configurable, .. } => *configurable = false,
        });
        Ok(())
    }
    pub(crate) fn own_descriptor(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<Option<Property>, EvalFailure> {
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Ok(None);
        };
        if let Some(property) = self.string_exotic_property(index, key)? {
            return Ok(Some(property));
        }
        self.reify_function_properties(index)?;
        let properties = match &self.heap[index] {
            HeapEntry::ModuleNamespace { module } => {
                let PropertyKey::Named(name) = key else {
                    return Ok(None);
                };
                return match self.namespace_export(*module, self.atoms.resolve(*name)) {
                    Ok(value) => Ok(value.map(|value| Property::Data {
                        value,
                        writable: true,
                        enumerable: true,
                        configurable: false,
                    })),
                    Err(kind) => Err(self.read_failure(kind)),
                };
            }
            HeapEntry::Array {
                elements,
                properties,
                length_writable,
                ..
            } => {
                if matches!(key, PropertyKey::Named(name) if self.atoms.eq_ascii(*name, "length")) {
                    return Ok(Some(Property::Data {
                        value: crate::number_value(elements.len() as f64),
                        writable: *length_writable,
                        enumerable: false,
                        configurable: false,
                    }));
                }
                if let Some(property) = properties.get(&self.shapes, key) {
                    return Ok(Some(property.clone()));
                }
                if let PropertyKey::Named(name) = key
                    && let Some(offset) = self.atoms.array_index(*name)
                    && let Some(value) = elements.get(offset as usize)
                    && *value != Value::HOLE
                {
                    return Ok(Some(Property::Data {
                        value: *value,
                        writable: true,
                        enumerable: true,
                        configurable: true,
                    }));
                }
                return Ok(None);
            }
            HeapEntry::TypedArray { properties, .. } => {
                if let PropertyKey::Named(name) = key
                    && let Some(typed_index) =
                        typedarray::typed_array_index(self.atoms.resolve(*name))
                {
                    let view = self.value_for_runtime_index(index)?;
                    let bounds = typedarray::typed_array_bounds(self, view)?;
                    return Ok(match typed_index {
                        Some(offset) if !bounds.out_of_bounds && offset < bounds.element_length => {
                            Some(Property::Data {
                                value: typedarray::read_element(self, view, offset)?,
                                writable: true,
                                enumerable: true,
                                configurable: true,
                            })
                        }
                        _ => None,
                    });
                }
                properties
            }
            HeapEntry::Object { properties, .. }
            | HeapEntry::Function { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::NativeFunction { properties, .. }
            | HeapEntry::RegExp { properties, .. }
            | HeapEntry::Date { properties, .. }
            | HeapEntry::Temporal { properties, .. }
            | HeapEntry::Intl { properties, .. }
            | HeapEntry::BuiltinIterator { properties, .. }
            | HeapEntry::Collection { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::Timeout { properties, .. }
            | HeapEntry::ArrayBuffer { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. }
            | HeapEntry::DataView { properties, .. }
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::ProxyRevoker { properties, .. } => properties,
            HeapEntry::ProcessEnv { .. } => {
                let PropertyKey::Named(name) = key else {
                    return Ok(None);
                };
                let text = self
                    .atoms
                    .utf8(*name)
                    .and_then(|key_str| self.host.env(key_str))
                    .map(EcmaString::encode);
                let Some(text) = text else {
                    return Ok(None);
                };
                let value = self
                    .allocate(HeapEntry::String(text))
                    .map_err(EvalFailure::Runtime)?;
                return Ok(Some(Property::Data {
                    value,
                    writable: true,
                    enumerable: true,
                    configurable: true,
                }));
            }
            _ => return Ok(None),
        };
        Ok(properties.get(&self.shapes, key).cloned())
    }
    /// ECMA-262 §7.2.10 SameValue(x, y) — like `same_value_zero` except that
    /// `+0` and `-0` are distinct. Mirrors the helper in `object.rs`; kept here
    /// so `validate_property_redefinition` does not depend on a private free
    /// function in another module.
    pub(super) fn same_value(&mut self, left: Value, right: Value) -> bool {
        match (left.decode(), right.decode()) {
            (Some(Decoded::Number(a)), Some(Decoded::Number(b))) => {
                if a.is_nan() && b.is_nan() {
                    return true;
                }
                if a == 0.0 && b == 0.0 {
                    return a.is_sign_positive() == b.is_sign_positive();
                }
                a == b
            }
            (Some(Decoded::Number(a)), Some(Decoded::Int32(b)))
            | (Some(Decoded::Int32(b)), Some(Decoded::Number(a))) => {
                // Interpret the two's-complement u32 payload as a signed i32.
                let b_f64 = f64::from(b as i32);
                if a == 0.0 && b_f64 == 0.0 {
                    return a.is_sign_positive();
                }
                a == b_f64
            }
            _ => self.same_value_zero(left, right),
        }
    }
    fn validate_property_redefinition(
        &mut self,
        current: Option<&Property>,
        next: &Property,
    ) -> Result<(), EvalFailure> {
        let Some(current) = current else {
            return Ok(());
        };
        if current.configurable() {
            return Ok(());
        }
        if next.configurable() {
            return Err(type_error(
                "Cannot redefine property: non-configurable property cannot be made configurable",
            ));
        }
        if next.enumerable() != current.enumerable() {
            return Err(type_error(
                "Cannot redefine property: cannot change enumerability of non-configurable property",
            ));
        }
        match (current, next) {
            (
                Property::Data {
                    writable, value, ..
                },
                Property::Data {
                    writable: next_writable,
                    value: next_value,
                    ..
                },
            ) => {
                if !*writable {
                    if *next_writable {
                        return Err(type_error(
                            "Cannot redefine property: cannot make non-writable property writable",
                        ));
                    }
                    if !self.same_value(*next_value, *value) {
                        return Err(type_error(
                            "Cannot redefine property: cannot change value of non-writable property",
                        ));
                    }
                }
            }
            (Property::Data { .. }, Property::Accessor { .. }) => {
                return Err(type_error(
                    "Cannot redefine property: cannot convert non-configurable data property to accessor",
                ));
            }
            (Property::Accessor { .. }, Property::Data { .. }) => {
                return Err(type_error(
                    "Cannot redefine property: cannot convert non-configurable accessor property to data",
                ));
            }
            (
                Property::Accessor { getter, setter, .. },
                Property::Accessor {
                    getter: next_getter,
                    setter: next_setter,
                    ..
                },
            ) => {
                if !self.same_value(
                    next_getter.unwrap_or(Value::UNDEFINED),
                    getter.unwrap_or(Value::UNDEFINED),
                ) {
                    return Err(type_error(
                        "Cannot redefine property: cannot change getter of non-configurable accessor property",
                    ));
                }
                if !self.same_value(
                    next_setter.unwrap_or(Value::UNDEFINED),
                    setter.unwrap_or(Value::UNDEFINED),
                ) {
                    return Err(type_error(
                        "Cannot redefine property: cannot change setter of non-configurable accessor property",
                    ));
                }
            }
        }
        Ok(())
    }
    pub(crate) fn define_descriptor(
        &mut self,
        object: Value,
        key: PropertyKey,
        descriptor: Property,
    ) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Err(type_error("Object.defineProperty called on non-object"));
        };
        self.reify_function_properties(index)?;
        if let Some(Property::Data {
            value: stored,
            enumerable,
            ..
        }) = self.string_exotic_property(index, &key)?
        {
            return match descriptor {
                Property::Data {
                    value,
                    writable: false,
                    enumerable: requested,
                    configurable: false,
                } if requested == enumerable && self.same_value(value, stored) => Ok(()),
                _ => Err(type_error("Cannot redefine property")),
            };
        }
        if let PropertyKey::Named(name) = &key
            && let Some(typed_index) = typedarray::typed_array_index(self.atoms.resolve(*name))
            && matches!(self.heap[index], HeapEntry::TypedArray { .. })
        {
            let Some(offset) = typed_index else {
                return Err(type_error("Invalid typed array index descriptor"));
            };
            let view = self.value_for_runtime_index(index)?;
            let bounds = typedarray::typed_array_bounds(self, view)?;
            if bounds.out_of_bounds || offset >= bounds.element_length {
                return Err(type_error("Invalid typed array index descriptor"));
            }
            let Property::Data {
                value,
                writable: true,
                enumerable: true,
                configurable: true,
            } = descriptor
            else {
                return Err(type_error("Invalid typed array index descriptor"));
            };
            return self.set_data_property_key(object, key, value);
        }
        if matches!(&key, PropertyKey::Named(name) if self.atoms.eq_ascii(*name, "length"))
            && matches!(self.heap[index], HeapEntry::Array { .. })
        {
            let Property::Data {
                value,
                writable,
                enumerable: false,
                configurable: false,
            } = descriptor
            else {
                return Err(type_error("Cannot redefine array length"));
            };
            let length = crate::exact_array_length(value)
                .ok_or_else(|| range_error("define array length"))?;
            let (old_length, old_property_bytes, length_writable) = match &self.heap[index] {
                HeapEntry::Array {
                    elements,
                    properties,
                    length_writable,
                    ..
                } => (
                    elements.len(),
                    properties.charge_bytes(&self.shapes, &self.atoms),
                    *length_writable,
                ),
                _ => unreachable!("array checked above"),
            };
            if writable && !length_writable {
                return Err(type_error("Cannot make array length writable"));
            }
            let growth = length
                .saturating_sub(old_length)
                .saturating_mul(std::mem::size_of::<Value>());
            self.charge_slot(index, growth)
                .map_err(EvalFailure::Runtime)?;
            let result = {
                let HeapEntry::Array {
                    elements,
                    properties,
                    kind,
                    length_writable,
                    ..
                } = &mut self.heap[index]
                else {
                    unreachable!("array checked above");
                };
                let result = define_array_length(
                    kind,
                    elements,
                    properties,
                    &self.atoms,
                    *length_writable,
                    &self.shapes,
                    length,
                );
                if !writable {
                    *length_writable = false;
                }
                result
            };
            let (new_length, new_property_bytes) = match &self.heap[index] {
                HeapEntry::Array {
                    elements,
                    properties,
                    ..
                } => (
                    elements.len(),
                    properties.charge_bytes(&self.shapes, &self.atoms),
                ),
                _ => unreachable!("array checked above"),
            };
            let released = old_length
                .saturating_sub(new_length)
                .saturating_mul(std::mem::size_of::<Value>())
                .saturating_add(old_property_bytes.saturating_sub(new_property_bytes));
            let released = if result.is_err() {
                released.saturating_add(growth)
            } else {
                released
            };
            self.refund_slot(index, released);
            return result;
        }
        if let HeapEntry::ProcessEnv { extensible, .. } = &self.heap[index] {
            let is_extensible = *extensible;
            let PropertyKey::Named(name) = &key else {
                return Err(type_error("Cannot define symbol property on process.env"));
            };
            let Some(name_str) = self.atoms.utf8(*name).map(str::to_owned) else {
                return Err(type_error(
                    "Cannot define invalid property name on process.env",
                ));
            };
            if self.host.env(&name_str).is_none() && !is_extensible {
                return Err(type_error(
                    "Cannot add property to non-extensible process.env",
                ));
            }
            let Property::Data {
                value,
                writable: true,
                enumerable: true,
                configurable: true,
            } = descriptor
            else {
                return Err(type_error(
                    "Cannot define non-standard property attributes on process.env",
                ));
            };
            let text = self.coerce_string_observable(value)?;
            let text = crate::host_objects::env_value_text_lossy(&text);
            self.host.set_env(&name_str, &text);
            return Ok(());
        }
        let (extensible, exists, property_growth, property_refund, element_growth, array_index) =
            match &self.heap[index] {
                HeapEntry::Object {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Function {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Script {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::NativeFunction {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::RegExp {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Date {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Temporal {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Intl {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::BuiltinIterator {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Collection {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::TypedArray {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::ArrayBuffer {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::SharedArrayBuffer {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::DataView {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::WeakRef {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::FinalizationRegistry {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::DisposableStack {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Timeout {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Promise {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::Generator {
                    properties,
                    extensible,
                    ..
                }
                | HeapEntry::AsyncGenerator {
                    properties,
                    extensible,
                    ..
                } => {
                    let exists = properties.contains_key(&self.shapes, &key);
                    let (property_growth, property_refund) = property_definition_charges(
                        properties,
                        &self.shapes,
                        &self.atoms,
                        &key,
                        &descriptor,
                    );
                    (
                        *extensible,
                        exists,
                        property_growth,
                        property_refund,
                        0,
                        None,
                    )
                }
                HeapEntry::Array {
                    elements,
                    properties,
                    extensible,
                    length_writable,
                    ..
                } => {
                    let array_index = key
                        .as_string(&self.atoms)
                        .and_then(crate::array_index)
                        .map(|offset| offset as usize);
                    let exists = properties.contains_key(&self.shapes, &key)
                        || array_index.is_some_and(|offset| {
                            elements
                                .get(offset)
                                .is_some_and(|element| *element != Value::HOLE)
                        });
                    if !*extensible && !exists {
                        return Err(type_error(
                            "Cannot define property, object is not extensible",
                        ));
                    }
                    if let Some(offset) = array_index
                        && offset >= elements.len()
                        && !*length_writable
                    {
                        return Err(type_error(
                            "Cannot define index beyond non-writable array length",
                        ));
                    }
                    let element_growth = array_index.map_or(0, |offset| {
                        (offset + 1)
                            .saturating_sub(elements.len())
                            .saturating_mul(std::mem::size_of::<Value>())
                    });
                    let (property_growth, property_refund) = property_definition_charges(
                        properties,
                        &self.shapes,
                        &self.atoms,
                        &key,
                        &descriptor,
                    );
                    (
                        *extensible,
                        exists,
                        property_growth,
                        property_refund,
                        element_growth,
                        array_index,
                    )
                }
                _ => return Err(type_error("Object.defineProperty called on non-object")),
            };
        if !extensible && !exists {
            return Err(type_error(
                "Cannot define property, object is not extensible",
            ));
        }
        let current = self.own_descriptor(object, &key)?;
        self.validate_property_redefinition(current.as_ref(), &descriptor)?;
        self.charge_slot(index, property_growth.saturating_add(element_growth))
            .map_err(EvalFailure::Runtime)?;
        let mut hole_store = None;
        match &mut self.heap[index] {
            HeapEntry::Array {
                elements,
                properties,
                kind,
                length_writable,
                ..
            } => {
                if let Some(offset) = array_index {
                    if elements.len() <= offset {
                        crate::array_set_length(
                            crate::ArrayVector { kind, elements },
                            properties,
                            &self.atoms,
                            *length_writable,
                            crate::number_value((offset + 1) as f64),
                            "define array index",
                            &self.shapes,
                        )?;
                    }
                    hole_store = Some(offset);
                }
                properties.insert(&mut self.shapes, key, descriptor);
            }
            HeapEntry::Object { properties, .. }
            | HeapEntry::Function { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::NativeFunction { properties, .. }
            | HeapEntry::RegExp { properties, .. }
            | HeapEntry::Date { properties, .. }
            | HeapEntry::Temporal { properties, .. }
            | HeapEntry::Intl { properties, .. }
            | HeapEntry::BuiltinIterator { properties, .. }
            | HeapEntry::Collection { properties, .. }
            | HeapEntry::TypedArray { properties, .. }
            | HeapEntry::ArrayBuffer { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. }
            | HeapEntry::DataView { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::Timeout { properties, .. }
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. } => {
                properties.insert(&mut self.shapes, key, descriptor);
            }
            _ => unreachable!("validated object cannot change heap entry kind"),
        }
        if let Some(offset) = hole_store {
            self.store_element(index, offset, Value::HOLE);
        }
        self.refund_slot(index, property_refund);
        Ok(())
    }
    pub(crate) fn define_descriptor_batch<const N: usize>(
        &mut self,
        object: Value,
        descriptors: [(PropertyKey, Property); N],
    ) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Err(type_error("Object.defineProperty called on non-object"));
        };
        let extensible = match &self.heap[index] {
            HeapEntry::Object { extensible, .. }
            | HeapEntry::Function { extensible, .. }
            | HeapEntry::Script { extensible, .. }
            | HeapEntry::NativeFunction { extensible, .. }
            | HeapEntry::RegExp { extensible, .. }
            | HeapEntry::Date { extensible, .. }
            | HeapEntry::Temporal { extensible, .. }
            | HeapEntry::Intl { extensible, .. }
            | HeapEntry::BuiltinIterator { extensible, .. }
            | HeapEntry::Collection { extensible, .. }
            | HeapEntry::TypedArray { extensible, .. }
            | HeapEntry::ArrayBuffer { extensible, .. }
            | HeapEntry::SharedArrayBuffer { extensible, .. }
            | HeapEntry::DataView { extensible, .. }
            | HeapEntry::Timeout { extensible, .. }
            | HeapEntry::DisposableStack { extensible, .. }
            | HeapEntry::Array { extensible, .. } => *extensible,
            _ => return Err(type_error("Object.defineProperty called on non-object")),
        };
        let mut growth = 0usize;
        let mut refund = 0usize;
        for (offset, (key, descriptor)) in descriptors.iter().enumerate() {
            if descriptors[..offset]
                .iter()
                .any(|(existing, _)| existing == key)
            {
                return Err(type_error("duplicate property in atomic descriptor batch"));
            }
            if matches!(&self.heap[index], HeapEntry::Array { .. })
                && matches!(key, PropertyKey::Named(name) if self.atoms.eq_ascii(*name, "length") || self.atoms.array_index(*name).is_some())
            {
                return Err(type_error(
                    "atomic descriptor batch cannot contain array index properties",
                ));
            }
            if matches!(&self.heap[index], HeapEntry::TypedArray { .. })
                && matches!(key, PropertyKey::Named(name) if typedarray::typed_array_index(self.atoms.resolve(*name)).is_some())
            {
                return Err(type_error(
                    "atomic descriptor batch cannot contain typed array index properties",
                ));
            }
            let current = self.own_descriptor(object, key)?;
            if !extensible && current.is_none() {
                return Err(type_error(
                    "Cannot define property, object is not extensible",
                ));
            }
            self.validate_property_redefinition(current.as_ref(), descriptor)?;
            let (added, removed) = match &self.heap[index] {
                HeapEntry::Object { properties, .. }
                | HeapEntry::Function { properties, .. }
                | HeapEntry::Script { properties, .. }
                | HeapEntry::NativeFunction { properties, .. }
                | HeapEntry::RegExp { properties, .. }
                | HeapEntry::Date { properties, .. }
                | HeapEntry::Temporal { properties, .. }
                | HeapEntry::Intl { properties, .. }
                | HeapEntry::BuiltinIterator { properties, .. }
                | HeapEntry::Collection { properties, .. }
                | HeapEntry::TypedArray { properties, .. }
                | HeapEntry::ArrayBuffer { properties, .. }
                | HeapEntry::SharedArrayBuffer { properties, .. }
                | HeapEntry::DataView { properties, .. }
                | HeapEntry::Timeout { properties, .. }
                | HeapEntry::DisposableStack { properties, .. }
                | HeapEntry::Array { properties, .. } => property_definition_charges(
                    properties,
                    &self.shapes,
                    &self.atoms,
                    key,
                    descriptor,
                ),
                _ => unreachable!("validated object cannot change heap entry kind"),
            };
            growth = growth.saturating_add(added);
            refund = refund.saturating_add(removed);
        }
        self.charge_slot(index, growth)
            .map_err(EvalFailure::Runtime)?;
        let properties = match &mut self.heap[index] {
            HeapEntry::Object { properties, .. }
            | HeapEntry::Function { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::NativeFunction { properties, .. }
            | HeapEntry::RegExp { properties, .. }
            | HeapEntry::Date { properties, .. }
            | HeapEntry::Temporal { properties, .. }
            | HeapEntry::Intl { properties, .. }
            | HeapEntry::BuiltinIterator { properties, .. }
            | HeapEntry::Collection { properties, .. }
            | HeapEntry::TypedArray { properties, .. }
            | HeapEntry::ArrayBuffer { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. }
            | HeapEntry::DataView { properties, .. }
            | HeapEntry::Timeout { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::Array { properties, .. } => properties,
            _ => unreachable!("validated object cannot change heap entry kind"),
        };
        for (key, descriptor) in descriptors {
            properties.insert(&mut self.shapes, key, descriptor);
        }
        self.refund_slot(index, refund);
        Ok(())
    }
    pub(crate) fn observable_property_key(
        &mut self,
        key: Value,
    ) -> Result<PropertyKey, EvalFailure> {
        let primitive = self.coerce_primitive_observable(key, true)?;
        Ok(
            match self.runtime_slot(primitive).map_err(EvalFailure::Runtime)? {
                Some(index) if matches!(self.heap[index], HeapEntry::Symbol { .. }) => {
                    PropertyKey::Symbol(index as u32)
                }
                Some(index) if matches!(self.heap[index], HeapEntry::PrivateName { .. }) => {
                    PropertyKey::Private(index as u32)
                }
                _ => {
                    let text = self.to_string(primitive)?;
                    PropertyKey::Named(self.intern(text))
                }
            },
        )
    }
    pub(crate) fn load_own_descriptor_slot(
        &mut self,
        object: Value,
        key: Value,
        slot: DescriptorSlot,
    ) -> Result<Value, EvalFailure> {
        if matches!(object.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return Err(type_error("Cannot convert undefined or null to object"));
        }
        let key = self.observable_property_key(key)?;
        let Some(property) = self.own_descriptor(object, &key)? else {
            return Ok(Value::UNDEFINED);
        };
        Ok(match (property, slot) {
            (Property::Data { value, .. }, DescriptorSlot::Value) => value,
            (Property::Accessor { getter, .. }, DescriptorSlot::Getter) => {
                getter.unwrap_or(Value::UNDEFINED)
            }
            (Property::Accessor { setter, .. }, DescriptorSlot::Setter) => {
                setter.unwrap_or(Value::UNDEFINED)
            }
            _ => Value::UNDEFINED,
        })
    }
    pub(crate) fn define_own_descriptor_slot(
        &mut self,
        object: Value,
        key: Value,
        src: Value,
        slot: DescriptorSlot,
    ) -> Result<(), EvalFailure> {
        let key = self.observable_property_key(key)?;
        if slot == DescriptorSlot::Entire {
            let property = Property::Data {
                value: src,
                writable: true,
                enumerable: true,
                configurable: true,
            };
            return self.define_descriptor(object, key, property);
        }
        let half = (src != Value::UNDEFINED).then_some(src);
        let updated = match (self.own_descriptor(object, &key)?, slot) {
            (None, DescriptorSlot::Value) => Property::Data {
                value: src,
                writable: true,
                enumerable: false,
                configurable: true,
            },
            (None, DescriptorSlot::Getter) => Property::Accessor {
                getter: half,
                setter: None,
                enumerable: false,
                configurable: true,
            },
            (None, DescriptorSlot::Setter) => Property::Accessor {
                getter: None,
                setter: half,
                enumerable: false,
                configurable: true,
            },
            (
                Some(Property::Data {
                    writable,
                    enumerable,
                    configurable,
                    ..
                }),
                DescriptorSlot::Value,
            ) => Property::Data {
                value: src,
                writable,
                enumerable,
                configurable,
            },
            (
                Some(Property::Accessor {
                    setter,
                    enumerable,
                    configurable,
                    ..
                }),
                DescriptorSlot::Getter,
            ) => Property::Accessor {
                getter: half,
                setter,
                enumerable,
                configurable,
            },
            (
                Some(Property::Accessor {
                    getter,
                    enumerable,
                    configurable,
                    ..
                }),
                DescriptorSlot::Setter,
            ) => Property::Accessor {
                getter,
                setter: half,
                enumerable,
                configurable,
            },
            _ => return Err(type_error("decorator replacement changes descriptor shape")),
        };
        self.define_descriptor(object, key, updated)
    }
}
fn property_definition_charges(
    properties: &PropertyMap,
    shapes: &ShapeTable,
    atoms: &crate::AtomTable,
    key: &PropertyKey,
    descriptor: &Property,
) -> (usize, usize) {
    match properties.get(shapes, key) {
        None => (
            key.charge_bytes(atoms)
                .saturating_add(descriptor.charge_bytes()),
            0,
        ),
        Some(existing) => {
            let old = existing.charge_bytes();
            let new = descriptor.charge_bytes();
            if new >= old {
                (new.saturating_sub(old), 0)
            } else {
                (0, old.saturating_sub(new))
            }
        }
    }
}
