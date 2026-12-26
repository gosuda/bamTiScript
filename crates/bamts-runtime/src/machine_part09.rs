use super::*;

impl<'a, H: Host> Machine<'a, H> {
    #[cfg(test)]
    pub(super) fn own_data_property(&self, index: usize, name: &str) -> Option<Value> {
        let properties = match &self.heap[index] {
            HeapEntry::Object { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::Array { properties, .. }
            | HeapEntry::Function { properties, .. }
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
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::ProxyRevoker { properties, .. }
            | HeapEntry::Timeout { properties, .. } => properties,
            _ => return None,
        };
        match properties.get_ascii(&self.shapes, &self.atoms, name) {
            Some(Property::Data { value, .. }) => Some(*value),
            _ => None,
        }
    }

    pub(super) fn prototype_index(&self, index: usize) -> Result<Option<usize>, EvalFailure> {
        let prototype = match &self.heap[index] {
            HeapEntry::Object { prototype, .. }
            | HeapEntry::Generator { prototype, .. }
            | HeapEntry::AsyncGenerator { prototype, .. }
            | HeapEntry::AsyncFromSync { prototype, .. }
            | HeapEntry::Script { prototype, .. }
            | HeapEntry::Array { prototype, .. }
            | HeapEntry::Function { prototype, .. }
            | HeapEntry::RegExp { prototype, .. }
            | HeapEntry::Date { prototype, .. }
            | HeapEntry::Temporal { prototype, .. }
            | HeapEntry::Intl { prototype, .. }
            | HeapEntry::BuiltinIterator { prototype, .. }
            | HeapEntry::Collection { prototype, .. }
            | HeapEntry::TypedArray { prototype, .. }
            | HeapEntry::ArrayBuffer { prototype, .. }
            | HeapEntry::SharedArrayBuffer { prototype, .. }
            | HeapEntry::DataView { prototype, .. }
            | HeapEntry::Promise { prototype, .. }
            | HeapEntry::WeakRef { prototype, .. }
            | HeapEntry::FinalizationRegistry { prototype, .. }
            | HeapEntry::DisposableStack { prototype, .. }
            | HeapEntry::Timeout { prototype, .. }
            | HeapEntry::ProcessEnv { prototype, .. } => *prototype,
            HeapEntry::ProxyRevoker { .. } => Some(self.intrinsics.function_prototype),
            HeapEntry::NativeFunction { prototype, .. } => {
                prototype.or(Some(self.intrinsics.function_prototype))
            }
            _ => None,
        };
        match prototype {
            Some(value) => self.runtime_slot(value).map_err(EvalFailure::Runtime),
            None => Ok(None),
        }
    }

    pub(super) fn value_for_runtime_index(&self, index: usize) -> Result<Value, EvalFailure> {
        let slot = u32::try_from(index + 1).map_err(|_| {
            EvalFailure::Throw(ThrowOrigin::RangeError {
                operation: "runtime heap slot exceeds u32",
            })
        })?;
        Ok(Value::heap_ref(
            SlotId::from_parts(RUNTIME_HEAP_SEGMENT, slot).expect("runtime heap slot is nonzero"),
        ))
    }

    pub(super) fn super_base(&mut self, home: Value) -> Result<Value, EvalFailure> {
        let home_index = self
            .runtime_slot(home)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "super home object is not an object",
            }))?;
        match self.internal_get_prototype_of(self.value_for_runtime_index(home_index)?)? {
            Some(base) => Ok(base),
            None => Ok(Value::NULL),
        }
    }

    pub(crate) fn inherits_from_prototype(
        &self,
        value: Value,
        prototype: Value,
    ) -> Result<bool, EvalFailure> {
        let Some(mut current) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        let Some(target) = self.runtime_slot(prototype).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        let mut traversed = 0;
        while let Some(next) = self.prototype_index(current)? {
            if next == target {
                return Ok(true);
            }
            current = next;
            traversed += 1;
            if traversed > self.heap.len() {
                return Ok(false);
            }
        }
        Ok(false)
    }

    // ---- property set ------------------------------------------------------

    pub(super) fn resolve_set(
        &mut self,
        object: Value,
        key: PropertyKey,
        value: Value,
        receiver: Value,
    ) -> Result<bool, EvalFailure> {
        let wrapper = self.value_to_object(object)?;
        if wrapper != object {
            return self.resolve_set(wrapper, key, value, receiver);
        }
        let index = match self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            Some(index) => index,
            None => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set property on primitive",
                }));
            }
        };
        if matches!(self.heap[index], HeapEntry::ModuleNamespace { .. }) {
            return Ok(false);
        }
        if matches!(self.heap[index], HeapEntry::ProcessEnv { .. }) {
            let PropertyKey::Named(name) = &key else {
                return Ok(true);
            };
            let Some(name) = self.atoms.utf8(*name).map(|name| name.to_owned()) else {
                return Ok(true);
            };
            let text = self.to_string(value)?;
            let text = crate::host_objects::env_value_text_lossy(&text);
            self.host.set_env(&name, &text);
            return Ok(true);
        }
        if matches!(self.heap[index], HeapEntry::TypedArray { .. })
            && matches!(&key, PropertyKey::Named(name) if typedarray::typed_array_index(self.atoms.resolve(*name)).is_some())
        {
            self.set_own_data(index, key, value)?;
            return Ok(true);
        }
        let mut node_index = index;
        let mut guard = 0;
        loop {
            if !matches!(key, PropertyKey::Private(_))
                && matches!(self.heap[node_index], HeapEntry::Proxy { .. })
            {
                return self.internal_set(
                    self.value_for_runtime_index(node_index)?,
                    key,
                    value,
                    receiver,
                );
            }
            let node = self.value_for_runtime_index(node_index)?;
            if let Some(descriptor) = self.own_descriptor(node, &key)? {
                return Ok(match descriptor {
                    Property::Accessor {
                        setter: Some(setter),
                        ..
                    } => {
                        self.call_value(setter, receiver, &[value])?;
                        true
                    }
                    Property::Accessor { setter: None, .. } => false,
                    Property::Data { writable: true, .. } => {
                        return self.ordinary_set_receiver(receiver, key, value);
                    }
                    Property::Data {
                        writable: false, ..
                    } => false,
                });
            }
            match self.prototype_index(node_index)? {
                Some(next) => node_index = next,
                None => break,
            }
            guard += 1;
            if guard > self.heap.len() + 1 {
                break;
            }
        }
        self.ordinary_set_receiver(receiver, key, value)
    }

    /// OrdinarySetWithOwnDescriptor's receiver tail: inspect the receiver's own
    /// descriptor and either update its value in place, reject, or create a
    /// fully attributed data property. A non-object receiver rejects.
    pub(super) fn ordinary_set_receiver(
        &mut self,
        receiver: Value,
        key: PropertyKey,
        value: Value,
    ) -> Result<bool, EvalFailure> {
        if !self.is_object(receiver) {
            return Ok(false);
        }
        let Some(existing) = self.internal_get_own_property(receiver, &key)? else {
            // (d) absent — CreateDataProperty with full attributes. Ordinary
            // receivers take the stored-property path so Array element writes
            // and TypedArray virtual writes land in the right slot.
            if !self.internal_is_extensible(receiver)? {
                return Ok(false);
            }
            if self.heap_entry_is_proxy_value(receiver) {
                return self
                    .internal_define_own_property(
                        receiver,
                        key,
                        crate::builtins::property_descriptor::PropertyDescriptor {
                            value: Some(value),
                            writable: Some(true),
                            enumerable: Some(true),
                            configurable: Some(true),
                            ..Default::default()
                        },
                    )
                    .map(|_| true);
            }
            let Some(index) = self.object_slot(receiver)? else {
                return Ok(false);
            };
            self.set_own_data(index, key, value)?;
            return Ok(true);
        };
        if existing.is_accessor() || existing.writable == Some(false) {
            return Ok(false);
        }
        // (c) existing writable data — value-only update, attributes preserved.
        if self.heap_entry_is_proxy_value(receiver) {
            return self
                .internal_define_own_property(
                    receiver,
                    key,
                    crate::builtins::property_descriptor::PropertyDescriptor {
                        value: Some(value),
                        writable: Some(true),
                        enumerable: Some(existing.enumerable == Some(true)),
                        configurable: Some(existing.configurable == Some(true)),
                        ..Default::default()
                    },
                )
                .map(|_| true);
        }
        // Ordinary receiver: the stored-property fast path keeps the exact
        // attributes and handles Array element / TypedArray virtual writes.
        let Some(index) = self.object_slot(receiver)? else {
            return Ok(false);
        };
        if self.is_array_length_key(index, &key) {
            let descriptor = crate::builtins::property_descriptor::PropertyDescriptor {
                value: Some(value),
                ..Default::default()
            };
            return self.array_define_length(index, descriptor);
        }
        self.set_own_data(index, key, value)?;
        Ok(true)
    }

    /// The heap slot of `value` when it is an object. A primitive receiver is
    /// valid in `[[Set]]`, but it can hold nothing.
    pub(super) fn object_slot(&self, value: Value) -> Result<Option<usize>, EvalFailure> {
        let slot = self.runtime_slot(value).map_err(EvalFailure::Runtime)?;
        Ok(slot.filter(|index| {
            !matches!(
                self.heap[*index],
                HeapEntry::String(_)
                    | HeapEntry::Rope { .. }
                    | HeapEntry::BigInt(_)
                    | HeapEntry::Symbol { .. }
            )
        }))
    }

    /// The site index of the instruction at `pc` in `(module, function)`.
    /// A non-site instruction, an unknown function, or an out-of-range pc
    /// yields none and the caller stays on the generic path.
    pub(super) fn get_cache_slot(
        &mut self,
        module: ModuleId,
        function: FunctionId,
        pc: usize,
        which: Which,
    ) -> Option<usize> {
        if !self.property_sites.contains_key(&(module, function)) {
            let code = self.module_code(module).functions()[function.get() as usize].code();
            self.property_sites
                .insert((module, function), FunctionSites::build(code));
        }
        self.property_sites
            .get(&(module, function))?
            .site_index(pc, which)
    }

    #[cfg(test)]
    pub(crate) fn function_sites(
        &mut self,
        module: ModuleId,
        function: FunctionId,
    ) -> &mut FunctionSites {
        if !self.property_sites.contains_key(&(module, function)) {
            let code = self.module_code(module).functions()[function.get() as usize].code();
            self.property_sites
                .insert((module, function), FunctionSites::build(code));
        }
        self.property_sites
            .get_mut(&(module, function))
            .expect("site table was just built")
    }

    /// The cached own-data value of `key` on `receiver` at `site`, or none
    /// when the site is empty, megamorphic, or the receiver does not match
    /// a cached shape and key.
    pub(crate) fn property_site_hit_get(
        &mut self,
        module: ModuleId,
        function: FunctionId,
        site: usize,
        receiver: Value,
        key: &PropertyKey,
    ) -> Option<Value> {
        let site_index = self.get_cache_slot(module, function, site, Which::Get)?;
        let index = self.runtime_slot(receiver).ok().flatten()?;

        {
            let HeapEntry::Object {
                properties,
                boxed_primitive: None,
                ..
            } = &self.heap[index]
            else {
                return None;
            };
            let PropertyMap::Shaped { shape, slots } = properties else {
                return None;
            };
            let site_state = &self.property_sites[&(module, function)].sites[site_index];
            let slot = site_state.slot(*shape, key)?;
            match slots.get(slot as usize) {
                Some(Property::Data { value, .. }) if *value != Value::UNINITIALIZED => {
                    Some(*value)
                }
                _ => None,
            }
        }
    }

    /// Records `(shape, key, slot)` at `site` when the generic read found the key
    /// as an own data property of a plain shaped object.
    pub(crate) fn property_site_record_get(
        &mut self,
        module: ModuleId,
        function: FunctionId,
        site: usize,
        receiver: Value,
        key: &PropertyKey,
    ) {
        let Some(site_index) = self.get_cache_slot(module, function, site, Which::Get) else {
            return;
        };
        let Some(index) = self.runtime_slot(receiver).ok().flatten() else {
            return;
        };
        let Some((shape, slot)) = (match &self.heap[index] {
            HeapEntry::Object {
                properties: PropertyMap::Shaped { shape, slots },
                boxed_primitive: None,
                ..
            } => self
                .shapes
                .slot_of(*shape, key)
                .and_then(|slot| match slots.get(slot as usize) {
                    Some(Property::Data { value, .. }) if *value != Value::UNINITIALIZED => {
                        Some((*shape, slot))
                    }
                    _ => None,
                }),
            _ => None,
        }) else {
            return;
        };
        let sites = self
            .property_sites
            .get_mut(&(module, function))
            .expect("site table was built above");
        sites.sites[site_index].record(shape, key.clone(), slot);
    }

    /// Writes `value` through the cache at `site` when the receiver matches
    /// a cached shape and key holding own writable data. Returns whether
    /// the cache handled the store.
    pub(crate) fn property_site_hit_set(
        &mut self,
        module: ModuleId,
        function: FunctionId,
        site: usize,
        receiver: Value,
        key: &PropertyKey,
        value: Value,
    ) -> Option<()> {
        let site_index = self.get_cache_slot(module, function, site, Which::Set)?;
        let index = self.runtime_slot(receiver).ok().flatten()?;
        let (shape, slot, property) = {
            let HeapEntry::Object {
                properties,
                boxed_primitive: None,
                ..
            } = &self.heap[index]
            else {
                return None;
            };
            let PropertyMap::Shaped { shape, slots } = properties else {
                return None;
            };
            let site_state = &self.property_sites[&(module, function)].sites[site_index];
            let slot = site_state.slot(*shape, key)?;
            match slots.get(slot as usize)? {
                Property::Data {
                    writable: true,
                    enumerable,
                    configurable,
                    ..
                } => (
                    *shape,
                    slot,
                    Property::Data {
                        value,
                        writable: true,
                        enumerable: *enumerable,
                        configurable: *configurable,
                    },
                ),
                _ => return None,
            }
        };
        let HeapEntry::Object { properties, .. } = &mut self.heap[index] else {
            unreachable!("object brand was checked above")
        };
        let PropertyMap::Shaped {
            shape: current,
            slots,
        } = properties
        else {
            unreachable!("shaped map was checked above")
        };
        debug_assert_eq!(*current, shape);
        slots[slot as usize] = property;
        Some(())
    }

    /// Records `(shape, key, slot)` at `site` when the key is already an own
    /// writable data property of a plain shaped object, so a later store
    /// keeps its attributes and never adds a property.
    pub(crate) fn property_site_record_set(
        &mut self,
        module: ModuleId,
        function: FunctionId,
        site: usize,
        receiver: Value,
        key: &PropertyKey,
    ) {
        let Some(site_index) = self.get_cache_slot(module, function, site, Which::Set) else {
            return;
        };
        let Some(index) = self.runtime_slot(receiver).ok().flatten() else {
            return;
        };
        let mut cacheable = None;
        if let HeapEntry::Object {
            properties: PropertyMap::Shaped { shape, slots },
            boxed_primitive: None,
            ..
        } = &self.heap[index]
            && let Some(slot) = self.shapes.slot_of(*shape, key)
            && let Some(Property::Data { writable: true, .. }) = slots.get(slot as usize)
        {
            cacheable = Some((*shape, slot));
        }
        let Some((shape, slot)) = cacheable else {
            return;
        };
        let sites = self
            .property_sites
            .get_mut(&(module, function))
            .expect("site table was built above");
        sites.sites[site_index].record(shape, key.clone(), slot);
    }

    pub(crate) fn set_super(
        &mut self,
        home: Value,
        receiver: Value,
        key: PropertyKey,
        value: Value,
    ) -> Result<SetOutcome, EvalFailure> {
        let base = self.super_base(home)?;
        if base == Value::NULL {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "set super property through null prototype",
            }));
        }
        let mut node = base;
        let mut guard = 0;
        loop {
            if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(node) {
                return if self.internal_set(node, key, value, receiver)? {
                    Ok(SetOutcome::Done)
                } else {
                    Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "assign to read only super property",
                    }))
                };
            }
            if let Some(descriptor) = self.own_descriptor(node, &key)? {
                match descriptor {
                    Property::Accessor {
                        setter: Some(setter),
                        ..
                    } => return Ok(SetOutcome::Setter(setter)),
                    Property::Accessor { setter: None, .. } => {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "set super property without setter",
                        }));
                    }
                    Property::Data {
                        writable: false, ..
                    } => {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "assign to read only super property",
                        }));
                    }
                    Property::Data { writable: true, .. } => break,
                }
            }
            let Some(index) = self.runtime_slot(node).map_err(EvalFailure::Runtime)? else {
                break;
            };
            match self.prototype_index(index)? {
                Some(next) => node = self.value_for_runtime_index(next)?,
                None => break,
            }
            guard += 1;
            if guard > self.heap.len() + 1 {
                break;
            }
        }
        if !self.is_object(receiver) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "set super property on primitive",
            }));
        }
        if !self.ordinary_set_receiver(receiver, key, value)? {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "assign to read only super property",
            }));
        }
        Ok(SetOutcome::Done)
    }

    pub(crate) fn get_super(
        &mut self,
        home: Value,
        receiver: Value,
        key: &PropertyKey,
    ) -> Result<Value, EvalFailure> {
        let base = self.super_base(home)?;
        if base == Value::NULL {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "get super property through null prototype",
            }));
        }
        self.internal_get(base, key, receiver)
    }

    pub(crate) fn is_array_length_key(&self, index: usize, key: &PropertyKey) -> bool {
        matches!(key, PropertyKey::Named(name) if self.atoms.eq_ascii(*name, "length"))
            && matches!(self.heap[index], HeapEntry::Array { .. })
    }

    /// `ToUint32` and then `ToNumber`, which both run user code and must agree.
    pub(super) fn array_length_value(&mut self, value: Value) -> Result<usize, EvalFailure> {
        let first = self.coerce_number_observable(value)?;
        let second = self.coerce_number_observable(value)?;
        let length = numeric_f64(first).map_or(0, to_uint32);
        if numeric_f64(second) == Some(f64::from(length)) {
            Ok(length as usize)
        } else {
            Err(EvalFailure::Throw(ThrowOrigin::RangeError {
                operation: "set array length",
            }))
        }
    }

    /// `ArraySetLength`. A non-configurable element stops a truncation there,
    /// which is reported as `false` after the elements above it have gone.
    pub(crate) fn array_define_length(
        &mut self,
        index: usize,
        descriptor: crate::builtins::property_descriptor::PropertyDescriptor,
    ) -> Result<bool, EvalFailure> {
        let length = descriptor
            .value
            .map(|value| self.array_length_value(value))
            .transpose()?;
        let HeapEntry::Array {
            elements,
            length_writable,
            ..
        } = &self.heap[index]
        else {
            unreachable!("array_define_length requires an array");
        };
        let (old_length, writable) = (elements.len(), *length_writable);
        if descriptor.is_accessor()
            || descriptor.enumerable == Some(true)
            || descriptor.configurable == Some(true)
            || (!writable
                && (descriptor.writable == Some(true)
                    || length.is_some_and(|length| length != old_length)))
        {
            return Ok(false);
        }
        let reached = match length {
            Some(length) if length != old_length => self.resize_array(index, length)?,
            _ => true,
        };
        if descriptor.writable == Some(false)
            && let HeapEntry::Array {
                length_writable, ..
            } = &mut self.heap[index]
        {
            *length_writable = false;
        }
        Ok(reached)
    }

    /// Resizes with the heap accounting, and says whether `length` was reached.
    pub(super) fn resize_array(
        &mut self,
        index: usize,
        length: usize,
    ) -> Result<bool, EvalFailure> {
        let old_length_and_bytes =
            |entry: &HeapEntry, shapes: &ShapeTable, atoms: &AtomTable| match entry {
                HeapEntry::Array {
                    elements,
                    properties,
                    ..
                } => (elements.len(), properties.charge_bytes(shapes, atoms)),
                _ => unreachable!("resize_array requires an array"),
            };
        let (old_length, old_property_bytes) =
            old_length_and_bytes(&self.heap[index], &self.shapes, &self.atoms);
        let growth = length
            .saturating_sub(old_length)
            .saturating_mul(std::mem::size_of::<Value>());
        self.charge_slot(index, growth)
            .map_err(EvalFailure::Runtime)?;
        let HeapEntry::Array {
            elements,
            properties,
            kind,
            ..
        } = &mut self.heap[index]
        else {
            unreachable!("resize_array requires an array");
        };
        let reached = apply_array_length(
            kind,
            elements,
            properties,
            &self.atoms,
            length,
            &self.shapes,
        );
        let (new_length, new_property_bytes) =
            old_length_and_bytes(&self.heap[index], &self.shapes, &self.atoms);
        let released = old_length
            .saturating_sub(new_length)
            .saturating_mul(std::mem::size_of::<Value>())
            .saturating_add(old_property_bytes.saturating_sub(new_property_bytes));
        self.refund_slot(index, released);
        Ok(reached)
    }

    pub(super) fn set_own_data(
        &mut self,
        index: usize,
        key: PropertyKey,
        value: Value,
    ) -> Result<(), EvalFailure> {
        if let PropertyKey::Named(name) = &key
            && let Some(typed_index) = typedarray::typed_array_index(self.atoms.resolve(*name))
            && matches!(self.heap[index], HeapEntry::TypedArray { .. })
        {
            let Some(offset) = typed_index else {
                return Ok(());
            };
            let view = self.value_for_runtime_index(index)?;
            typedarray::write_element(self, view, offset, value)?;
            return Ok(());
        }
        if self.is_array_length_key(index, &key) {
            let descriptor = crate::builtins::property_descriptor::PropertyDescriptor {
                value: Some(value),
                ..Default::default()
            };
            return if self.array_define_length(index, descriptor)? {
                Ok(())
            } else {
                Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set array length",
                }))
            };
        }
        if let HeapEntry::Array {
            elements,
            length_writable,
            ..
        } = &self.heap[index]
            && let Some(offset) = key.as_string(&self.atoms).and_then(array_index)
            && offset as usize >= elements.len()
            && !*length_writable
        {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "add index beyond non-writable array length",
            }));
        }
        let (properties, extensible, virtual_exists) = match &self.heap[index] {
            HeapEntry::Object {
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
            }
            | HeapEntry::AsyncFromSync {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Script {
                properties,
                extensible,
                ..
            }
            | HeapEntry::Function {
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
            | HeapEntry::Promise {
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
            } => (Some(properties), *extensible, false),
            HeapEntry::Array {
                elements,
                properties,
                extensible,
                ..
            } => {
                let virtual_exists = key.as_string(&self.atoms).is_some_and(|name| {
                    name.eq_ascii("length")
                        || array_index(name).is_some_and(|offset| {
                            elements
                                .get(offset as usize)
                                .is_some_and(|element| *element != Value::HOLE)
                        })
                });
                (Some(properties), *extensible, virtual_exists)
            }
            _ => (None, true, false),
        };
        if let Some(property) = properties.and_then(|properties| properties.get(&self.shapes, &key))
        {
            match property {
                Property::Data {
                    writable: false, ..
                }
                | Property::Accessor { .. } => {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "assign to read only property",
                    }));
                }
                Property::Data { writable: true, .. } => {}
            }
        } else if !extensible && !virtual_exists {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "add property to non-extensible object",
            }));
        }

        let growth = match &self.heap[index] {
            HeapEntry::Object { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::Function { properties, .. }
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
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::ProxyRevoker { properties, .. }
            | HeapEntry::Timeout { properties, .. } => {
                usize::from(!properties.contains_key(&self.shapes, &key))
                    * key.charge_bytes(&self.atoms)
            }
            HeapEntry::Array {
                elements,
                properties,
                ..
            } => match &key {
                PropertyKey::Named(name) if self.atoms.eq_ascii(*name, "length") => 0,
                PropertyKey::Named(name) => {
                    if let Some(offset) = self.atoms.array_index(*name) {
                        (offset as usize + 1)
                            .saturating_sub(elements.len())
                            .saturating_mul(std::mem::size_of::<Value>())
                    } else {
                        usize::from(!properties.contains_key(&self.shapes, &key))
                            * key.charge_bytes(&self.atoms)
                    }
                }
                PropertyKey::Symbol(_) | PropertyKey::Private(_) => {
                    usize::from(!properties.contains_key(&self.shapes, &key))
                        * key.charge_bytes(&self.atoms)
                }
            },
            HeapEntry::Proxy { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set property on proxy",
                }));
            }
            HeapEntry::String(_) | HeapEntry::Rope { .. } | HeapEntry::BigInt(_) => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set property on primitive",
                }));
            }
            HeapEntry::Symbol { .. }
            | HeapEntry::PrivateName { .. }
            | HeapEntry::Iterator { .. }
            | HeapEntry::PromiseResolver { .. }
            | HeapEntry::PromiseAll { .. }
            | HeapEntry::AsyncActivation { .. }
            | HeapEntry::PromiseAllElement { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set property on non-object",
                }));
            }
            HeapEntry::ProcessEnv { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set internal process environment",
                }));
            }
            HeapEntry::ModuleNamespace { .. } | HeapEntry::ExternalModuleNamespace { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "assign to module namespace",
                }));
            }
            HeapEntry::HashState { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "assign to hash state",
                }));
            }
            HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
        };
        self.charge_slot(index, growth)
            .map_err(EvalFailure::Runtime)?;
        let direct_store = match &mut self.heap[index] {
            HeapEntry::Object { properties, .. }
            | HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::Function { properties, .. }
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
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::ProxyRevoker { properties, .. }
            | HeapEntry::Timeout { properties, .. } => {
                let descriptor = match properties.get(&self.shapes, &key) {
                    Some(Property::Data {
                        writable,
                        enumerable,
                        configurable,
                        ..
                    }) => Property::Data {
                        value,
                        writable: *writable,
                        enumerable: *enumerable,
                        configurable: *configurable,
                    },
                    _ => Property::Data {
                        value,
                        writable: true,
                        enumerable: true,
                        configurable: true,
                    },
                };
                properties.insert(&mut self.shapes, key, descriptor);
                None
            }
            HeapEntry::Array {
                elements,
                properties,
                kind,
                length_writable,
                ..
            } => {
                let mut direct_store = None;
                match key {
                    PropertyKey::Named(name) => {
                        if let Some(offset) = self.atoms.array_index(name) {
                            let offset = offset as usize;
                            if elements.len() < offset {
                                array_set_length(
                                    ArrayVector { kind, elements },
                                    properties,
                                    &self.atoms,
                                    *length_writable,
                                    number_value((offset + 1) as f64),
                                    "set array index",
                                    &self.shapes,
                                )?;
                            }
                            let key = PropertyKey::Named(name);
                            if let Some(Property::Data { value: stored, .. }) =
                                properties.get_mut(&self.shapes, &key)
                            {
                                *stored = value;
                            } else {
                                direct_store = Some(offset);
                            }
                        } else {
                            let key = PropertyKey::Named(name);
                            let descriptor = match properties.get(&self.shapes, &key) {
                                Some(Property::Data {
                                    writable,
                                    enumerable,
                                    configurable,
                                    ..
                                }) => Property::Data {
                                    value,
                                    writable: *writable,
                                    enumerable: *enumerable,
                                    configurable: *configurable,
                                },
                                _ => Property::Data {
                                    value,
                                    writable: true,
                                    enumerable: true,
                                    configurable: true,
                                },
                            };
                            properties.insert(&mut self.shapes, key, descriptor);
                        }
                    }
                    identity @ (PropertyKey::Symbol(_) | PropertyKey::Private(_)) => {
                        let descriptor = match properties.get(&self.shapes, &identity) {
                            Some(Property::Data {
                                writable,
                                enumerable,
                                configurable,
                                ..
                            }) => Property::Data {
                                value,
                                writable: *writable,
                                enumerable: *enumerable,
                                configurable: *configurable,
                            },
                            _ => Property::Data {
                                value,
                                writable: true,
                                enumerable: true,
                                configurable: true,
                            },
                        };
                        properties.insert(&mut self.shapes, identity, descriptor);
                    }
                }
                direct_store
            }
            HeapEntry::ProcessEnv { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set internal process environment",
                }));
            }
            _ => unreachable!("primitive and identity entries rejected above"),
        };
        if let Some(offset) = direct_store {
            self.store_element(index, offset, value);
        }
        Ok(())
    }
}
