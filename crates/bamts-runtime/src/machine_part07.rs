use super::*;

impl<'a, H: Host> Machine<'a, H> {
    /// [`Machine::execute_call`], which releases what this holds for a forward.
    pub(super) fn execute_call_forwarding(
        &mut self,
        request: CallRequest<'_>,
    ) -> Result<(), RuntimeError> {
        let CallRequest {
            callee,
            this_value,
            arguments,
            destination,
            call_pc,
            constructed,
            new_target,
        } = request;
        let mut callee = callee;
        let mut this_value = this_value;
        let mut arguments = Cow::Borrowed(arguments);
        loop {
            match self.callee_kind(callee) {
                Ok(CalleeKind::Runtime {
                    target,
                    captures,
                    context,
                }) => {
                    if self.stack_overflows() {
                        return self.resolve_failure(EvalFailure::Throw(STACK_OVERFLOW), call_pc);
                    }
                    let flags = self.module_code(target.module).functions()
                        [target.function.get() as usize]
                        .flags();
                    if flags.is_generator {
                        let start = GeneratorStart {
                            target,
                            captures,
                            context,
                            this_value,
                            new_target,
                            args: arguments.as_ref().to_vec(),
                        };
                        return match self.start_generator(start, flags) {
                            Ok(generator) => {
                                if let Some(register) = destination {
                                    self.write_register(self.frames.len() - 1, register, generator);
                                }
                                Ok(())
                            }
                            Err(failure) => self.resolve_failure(failure, call_pc),
                        };
                    }
                    if flags.is_async && !flags.is_generator {
                        return match crate::vm::generator_async::start_async_function(
                            self,
                            target,
                            &captures,
                            context,
                            this_value,
                            new_target,
                            arguments.as_ref(),
                        ) {
                            Ok(promise) => {
                                if let Some(register) = destination {
                                    self.write_register(self.frames.len() - 1, register, promise);
                                }
                                Ok(())
                            }
                            Err(failure) => self.resolve_failure(failure, call_pc),
                        };
                    }
                    return self.push_frame(ActivationRequest {
                        target,
                        captures: &captures,
                        context,
                        this_value,
                        new_target,
                        arguments: arguments.as_ref(),
                        return_to: Some(ReturnTo {
                            destination: destination.map(|register| register as usize),
                            call_pc,
                            constructed,
                        }),
                    });
                }
                Ok(CalleeKind::Builtin { id }) => {
                    match self.call_builtin(id, this_value, arguments.as_ref(), false) {
                        Ok(intrinsics::BuiltinOutcome::Value(value)) => {
                            if let Some(register) = destination {
                                self.write_register(self.frames.len() - 1, register, value);
                            }
                            return Ok(());
                        }
                        Ok(intrinsics::BuiltinOutcome::Call {
                            callee: next,
                            this_value: next_this,
                            arguments: next_arguments,
                        }) => {
                            self.hold_forwarded_call(next, next_this, &next_arguments);
                            callee = next;
                            this_value = next_this;
                            arguments = Cow::Owned(next_arguments);
                        }
                        Ok(intrinsics::BuiltinOutcome::GeneratorResume {
                            generator,
                            completion,
                        }) => match self.resume_generator(generator, completion) {
                            Ok(value) => {
                                if let Some(register) = destination {
                                    self.write_register(self.frames.len() - 1, register, value);
                                }
                                return Ok(());
                            }
                            Err(failure) => return self.resolve_failure(failure, call_pc),
                        },
                        Ok(intrinsics::BuiltinOutcome::AsyncGeneratorResume {
                            generator,
                            completion,
                        }) => match self.enqueue_async_generator_request(generator, completion) {
                            Ok(value) => {
                                if let Some(register) = destination {
                                    self.write_register(self.frames.len() - 1, register, value);
                                }
                                return Ok(());
                            }
                            Err(failure) => return self.resolve_failure(failure, call_pc),
                        },
                        Err(failure) => return self.resolve_failure(failure, call_pc),
                    }
                }
                Ok(CalleeKind::Bound) => {
                    let bound = self
                        .flatten_bound(callee, this_value, arguments.as_ref(), Value::UNDEFINED)
                        .map_err(|kind| self.error_here_at(kind, call_pc))?;
                    callee = bound.target;
                    if constructed.is_none() {
                        this_value = bound.this_value;
                    }
                    arguments = Cow::Owned(bound.arguments);
                }
                Ok(CalleeKind::Proxy) => {
                    let arguments = arguments.as_ref().to_vec();
                    match self.with_proxy_dispatch(|machine| {
                        crate::builtins::proxy::call(machine, callee, this_value, &arguments)
                    }) {
                        Ok(value) => {
                            if let Some(register) = destination {
                                self.write_register(self.frames.len() - 1, register, value);
                            }
                            return Ok(());
                        }
                        Err(failure) => return self.resolve_failure(failure, call_pc),
                    }
                }
                Ok(CalleeKind::ProxyRevoker) => {
                    match crate::builtins::proxy::call_revoker(self, callee) {
                        Ok(value) => {
                            if let Some(register) = destination {
                                self.write_register(self.frames.len() - 1, register, value);
                            }
                            return Ok(());
                        }
                        Err(failure) => return self.resolve_failure(failure, call_pc),
                    }
                }
                Ok(CalleeKind::NotCallable) => return self.throw_type("call", call_pc),
                Err(kind) => return Err(self.error_here_at(kind, call_pc)),
            }
        }
    }

    pub(super) fn execute_construct(
        &mut self,
        callee: Value,
        new_target: Value,
        arguments: &[Value],
        destination: u32,
        call_pc: usize,
    ) -> Result<(), RuntimeError> {
        let mut callee = callee;
        let mut new_target = new_target;
        let mut arguments = Cow::Borrowed(arguments);
        if matches!(self.callee_kind(callee), Ok(CalleeKind::Bound)) {
            let bound = self
                .flatten_bound(callee, Value::UNDEFINED, arguments.as_ref(), new_target)
                .map_err(|kind| self.error_here_at(kind, call_pc))?;
            new_target = bound.new_target;
            callee = bound.target;
            arguments = Cow::Owned(bound.arguments);
        }
        if matches!(
            self.callee_kind(callee),
            Ok(CalleeKind::Proxy | CalleeKind::ProxyRevoker)
        ) {
            return match self.internal_construct(callee, arguments.as_ref(), new_target) {
                Ok(value) => {
                    self.write_register(self.frames.len() - 1, destination, value);
                    Ok(())
                }
                Err(failure) => self.resolve_failure(failure, call_pc),
            };
        }
        match self.is_constructor(callee) {
            Ok(true) => {}
            Ok(false) => return self.throw_type("construct", call_pc),
            Err(failure) => return self.resolve_failure(failure, call_pc),
        }
        let index = match self.runtime_slot(callee) {
            Ok(Some(index)) => index,
            Ok(None) => return self.throw_type("construct", call_pc),
            Err(kind) => return Err(self.error_here_at(kind, call_pc)),
        };
        let builtin = match &self.heap[index] {
            HeapEntry::NativeFunction {
                callable: NativeCallable::Builtin(id),
                ..
            } => Some(*id),
            _ => None,
        };
        if let Some(id) = builtin {
            return match self.call_builtin_with_new_target(
                id,
                Value::UNDEFINED,
                arguments.as_ref(),
                true,
                new_target,
            ) {
                Ok(intrinsics::BuiltinOutcome::Value(value)) => {
                    self.write_register(self.frames.len() - 1, destination, value);
                    Ok(())
                }
                Ok(
                    intrinsics::BuiltinOutcome::Call { .. }
                    | intrinsics::BuiltinOutcome::GeneratorResume { .. }
                    | intrinsics::BuiltinOutcome::AsyncGeneratorResume { .. },
                ) => self.throw_type("construct", call_pc),
                Err(failure) => self.resolve_failure(failure, call_pc),
            };
        }
        if !matches!(
            self.heap[index],
            HeapEntry::Function { .. } | HeapEntry::NativeFunction { .. }
        ) {
            return self.throw_type("construct", call_pc);
        }
        if let HeapEntry::Function {
            module, function, ..
        } = self.heap[index]
            && !self.module_code(module).functions()[function.get() as usize]
                .flags()
                .is_constructable
        {
            return self.throw_type("construct", call_pc);
        }
        let object = match self.allocate_constructed_receiver(new_target) {
            Ok(object) => object,
            Err(failure) => return self.resolve_failure(failure, call_pc),
        };
        self.execute_call(CallRequest {
            callee,
            this_value: object,
            arguments: arguments.as_ref(),
            destination: Some(destination),
            call_pc,
            constructed: Some(object),
            new_target,
        })
    }

    pub(crate) fn constructed_prototype(&mut self, callee: Value) -> Result<Value, EvalFailure> {
        let index = self
            .runtime_slot(callee)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: callee,
            }))?;
        let key = PropertyKey::Named(self.intern_str("prototype"));
        let base = self.value_for_runtime_index(index)?;
        let prototype = self.internal_get(base, &key, callee)?;
        Ok(if self.is_object(prototype) {
            prototype
        } else {
            self.intrinsics.object_prototype
        })
    }

    pub(super) fn allocate_constructed_receiver(
        &mut self,
        callee: Value,
    ) -> Result<Value, EvalFailure> {
        let prototype = self.constructed_prototype(callee)?;
        self.allocate_constructed_receiver_with(prototype)
            .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn allocate_constructed_receiver_with(
        &mut self,
        prototype: Value,
    ) -> Result<Value, RuntimeErrorKind> {
        self.allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            boxed_primitive: None,
            extensible: true,
        })
    }

    pub(crate) fn store_element(&mut self, array_slot: usize, index: usize, value: Value) {
        let HeapEntry::Array { elements, kind, .. } = &mut self.heap[array_slot] else {
            unreachable!("element store requires an array slot");
        };
        let next_kind = kind.including(value);
        debug_assert!(next_kind.admits(value));
        if index == elements.len() {
            elements.push(value);
        } else {
            elements[index] = value;
        }
        *kind = next_kind;
        if elements.len() <= 64 {
            debug_assert!(next_kind.matches(elements));
        }
    }

    pub(crate) fn replace_element_vector(&mut self, array_slot: usize, elements: Vec<Value>) {
        install_element_vector(&mut self.heap, array_slot, elements);
    }

    pub(crate) fn array_elements(&self, value: Value) -> Result<Option<Vec<Value>>, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(None);
        };
        match &self.heap[index] {
            HeapEntry::Array { elements, .. } => Ok(Some(elements.clone())),
            _ => Ok(None),
        }
    }

    /// Returns the array length without cloning the element vector.
    pub(crate) fn array_len(&self, value: Value) -> Result<Option<usize>, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(None);
        };
        match &self.heap[index] {
            HeapEntry::Array { elements, .. } => Ok(Some(elements.len())),
            _ => Ok(None),
        }
    }

    fn packed_numeric_element_slot(&self, array: Value, index: Value) -> Option<(usize, usize)> {
        let slot = self.runtime_slot(array).ok().flatten()?;
        let signed = index.as_int32()? as i32;
        let position = usize::try_from(signed).ok()?;
        let target_index = signed as u32;
        match &self.heap[slot] {
            HeapEntry::Array {
                kind,
                elements,
                properties,
                ..
            } if *kind != ArrayElementKind::Any
                && position < elements.len()
                && (match properties {
                    PropertyMap::Shaped { slots, .. } => slots.is_empty(),
                    PropertyMap::Dictionary { index, .. } => index.is_empty(),
                } || !properties.iter(&self.shapes).any(|(key, _)| {
                    matches!(
                        key,
                        PropertyKey::Named(name)
                            if self.atoms.array_index(*name) == Some(target_index)
                    )
                })) =>
            {
                Some((slot, position))
            }
            _ => None,
        }
    }

    /// The element at `index` when `array` holds only numbers and `index` is an
    /// in-bounds Int32; `None` otherwise, so the caller falls back to the
    /// generic read.
    pub(crate) fn array_element_number(&self, array: Value, index: Value) -> Option<Value> {
        let (slot, position) = self.packed_numeric_element_slot(array, index)?;
        match &self.heap[slot] {
            HeapEntry::Array { elements, .. } => Some(elements[position]),
            _ => None,
        }
    }

    /// True when [`Machine::set_array_element_number`] can update `array[index]`
    /// directly without consulting generic `[[Set]]` semantics.
    pub(crate) fn can_set_array_element_number(
        &self,
        array: Value,
        index: Value,
        value: Value,
    ) -> bool {
        matches!(value.decode(), Some(Decoded::Int32(_) | Decoded::Number(_)))
            && self.packed_numeric_element_slot(array, index).is_some()
    }

    /// Updates `array[index] = value` in place when `array` is a packed numeric
    /// array, `index` is an in-bounds `Int32`, and `value` is numeric (`Int32`
    /// or `Number`); returns `None` with zero side effect otherwise.
    pub(crate) fn set_array_element_number(
        &mut self,
        array: Value,
        index: Value,
        value: Value,
    ) -> Option<()> {
        if !matches!(value.decode(), Some(Decoded::Int32(_) | Decoded::Number(_))) {
            return None;
        }
        let (slot, position) = self.packed_numeric_element_slot(array, index)?;
        self.store_element(slot, position, value);
        Some(())
    }

    #[cfg(test)]
    pub(super) fn array_element_kind(&self, value: Value) -> Option<ArrayElementKind> {
        let index = self.runtime_slot(value).ok().flatten()?;
        match &self.heap[index] {
            HeapEntry::Array { kind, .. } => Some(*kind),
            _ => None,
        }
    }

    pub(crate) fn array_length(&self, value: Value) -> Result<usize, EvalFailure> {
        self.array_len(value)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "array method called on incompatible receiver",
            }))
    }

    pub(crate) fn replace_array_elements(
        &mut self,
        value: Value,
        elements: Vec<Value>,
    ) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "array method called on incompatible receiver",
            }));
        };
        let old_length = match &self.heap[index] {
            HeapEntry::Array { elements, .. } => elements.len(),
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "array method called on incompatible receiver",
                }));
            }
        };
        let element_bytes = std::mem::size_of::<Value>();
        let growth = elements
            .len()
            .saturating_sub(old_length)
            .saturating_mul(element_bytes);
        self.charge_slot(index, growth)
            .map_err(EvalFailure::Runtime)?;
        let released = old_length
            .saturating_sub(elements.len())
            .saturating_mul(element_bytes);
        self.replace_element_vector(index, elements);
        self.refund_slot(index, released);
        Ok(())
    }

    /// The UTF-16 units of a string or rope entry. A rope is walked with an
    /// explicit stack and the entry is replaced by its flat text, so later
    /// reads copy nothing.
    pub(crate) fn flat_string(&mut self, slot: usize) -> EcmaString {
        if let HeapEntry::String(text) = &self.heap[slot] {
            return text.clone();
        }
        let HeapEntry::Rope { left, right, len } = &self.heap[slot] else {
            unreachable!("flat_string reads a string or rope entry");
        };
        let (left, right, len) = (*left, *right, *len as usize);
        let mut units = Vec::with_capacity(len);
        let mut stack = vec![right, left];
        while let Some(value) = stack.pop() {
            let child = self
                .runtime_slot(value)
                .ok()
                .flatten()
                .expect("rope halves are runtime string entries");
            match &self.heap[child] {
                HeapEntry::String(text) => units.extend_from_slice(text.as_units()),
                HeapEntry::Rope { left, right, .. } => {
                    stack.push(*right);
                    stack.push(*left);
                }
                _ => unreachable!("rope halves are string entries"),
            }
        }
        debug_assert_eq!(units.len(), len);
        let text = EcmaString::from_units(&units);
        self.heap[slot] = HeapEntry::String(text.clone());
        self.charge_flattened_rope(slot, len);
        text
    }

    /// Moves a flattened rope's charge from its node cost to its flat text. The
    /// creation check already required room for this text; the heap may have
    /// grown since, in which case the next allocation reports the limit.
    pub(super) fn charge_flattened_rope(&mut self, slot: usize, len: usize) {
        self.sync_slot_ledger();
        let extra = len.saturating_mul(2).saturating_sub(ROPE_NODE_BYTES);
        self.slot_bytes[slot] += extra;
        self.heap_bytes += extra;
        self.request_garbage_collection();
    }

    /// The UTF-16 length of a string or rope entry, without flattening it.
    pub(crate) fn string_len(&self, slot: usize) -> usize {
        match &self.heap[slot] {
            HeapEntry::String(text) => text.len_units(),
            HeapEntry::Rope { len, .. } => *len as usize,
            _ => unreachable!("string_len reads a string or rope entry"),
        }
    }

    /// Whether the entry at `slot` is still an unflattened rope.
    #[cfg(test)]
    pub(super) fn is_rope(&self, slot: usize) -> bool {
        matches!(self.heap[slot], HeapEntry::Rope { .. })
    }

    /// The heap slot of a value holding a string or a rope.
    pub(super) fn string_slot(&self, value: Value) -> Option<usize> {
        let index = self.runtime_slot(value).ok().flatten()?;
        matches!(
            &self.heap[index],
            HeapEntry::String(_) | HeapEntry::Rope { .. }
        )
        .then_some(index)
    }

    pub(crate) fn string_value(&mut self, value: Value) -> Option<EcmaString> {
        let index = self.string_slot(value)?;
        Some(self.flat_string(index))
    }

    pub(crate) fn get_named_property(
        &mut self,
        object: Value,
        name: &str,
    ) -> Result<Value, EvalFailure> {
        self.get_property_ascii(object, name)
    }

    pub(super) fn get_property_ascii(
        &mut self,
        object: Value,
        name: &str,
    ) -> Result<Value, EvalFailure> {
        debug_assert!(name.is_ascii());
        if let Some(atom) = self.atoms.find(name) {
            return self.internal_get(object, &PropertyKey::Named(atom), object);
        }
        self.get_property_never_interned(object, name)
    }
    /// Reads a name that was never interned. No ordinary map can hold it,
    /// so only exotic reads observe it and anything else is absent.
    /// Exotic nodes fall back to the interning path, which stays correct.
    pub(super) fn get_property_never_interned(
        &mut self,
        object: Value,
        name: &str,
    ) -> Result<Value, EvalFailure> {
        let slot = self.runtime_slot(object).map_err(EvalFailure::Runtime)?;
        let start = match slot {
            Some(index) => Some(index),
            None => match object.decode() {
                Some(Decoded::Boolean(_)) => self
                    .runtime_slot(self.intrinsics.boolean_prototype)
                    .map_err(EvalFailure::Runtime)?,
                Some(Decoded::Number(_) | Decoded::Int32(_)) => self
                    .runtime_slot(self.intrinsics.number_prototype)
                    .map_err(EvalFailure::Runtime)?,
                _ => return Ok(Value::UNDEFINED),
            },
        };
        let Some(mut node) = start else {
            return Ok(Value::UNDEFINED);
        };
        for _ in 0..=self.heap.len() {
            if matches!(self.heap[node], HeapEntry::Proxy { .. })
                || Self::observes_fresh_name(&self.heap[node])
            {
                let atom = self.intern_str(name);
                return self.internal_get(object, &PropertyKey::Named(atom), object);
            }
            match self.prototype_index(node)? {
                Some(next) => node = next,
                None => return Ok(Value::UNDEFINED),
            }
        }
        Ok(Value::UNDEFINED)
    }
    /// Reports whether `entry` can observe a property name that was never
    /// interned: exotic string, element, function, namespace, boxed, and
    /// environment reads key on the name text rather than the atom.
    pub(super) fn observes_fresh_name(entry: &HeapEntry) -> bool {
        match entry {
            HeapEntry::Object {
                boxed_primitive: Some(_),
                ..
            }
            | HeapEntry::String(_)
            | HeapEntry::Rope { .. }
            | HeapEntry::Array { .. }
            | HeapEntry::TypedArray { .. }
            | HeapEntry::Function { .. }
            | HeapEntry::ModuleNamespace { .. }
            | HeapEntry::ExternalModuleNamespace { .. }
            | HeapEntry::HashState { .. }
            | HeapEntry::ProcessEnv { .. } => true,
            HeapEntry::Vacant
            | HeapEntry::BigInt(_)
            | HeapEntry::Object {
                boxed_primitive: None,
                ..
            }
            | HeapEntry::Script { .. }
            | HeapEntry::Symbol { .. }
            | HeapEntry::PrivateName { .. }
            | HeapEntry::RegExp { .. }
            | HeapEntry::Date { .. }
            | HeapEntry::Temporal { .. }
            | HeapEntry::Intl { .. }
            | HeapEntry::Collection { .. }
            | HeapEntry::DataView { .. }
            | HeapEntry::ArrayBuffer { .. }
            | HeapEntry::SharedArrayBuffer { .. }
            | HeapEntry::WeakRef { .. }
            | HeapEntry::FinalizationRegistry { .. }
            | HeapEntry::BuiltinIterator { .. }
            | HeapEntry::Iterator { .. }
            | HeapEntry::Generator { .. }
            | HeapEntry::AsyncGenerator { .. }
            | HeapEntry::AsyncFromSync { .. }
            | HeapEntry::DisposableStack { .. }
            | HeapEntry::Promise { .. }
            | HeapEntry::Timeout { .. }
            | HeapEntry::PromiseResolver { .. }
            | HeapEntry::PromiseAll { .. }
            | HeapEntry::PromiseAllElement { .. }
            | HeapEntry::AsyncActivation { .. }
            | HeapEntry::NativeFunction { .. }
            | HeapEntry::Proxy { .. }
            | HeapEntry::ProxyRevoker { .. } => false,
        }
    }

    pub(crate) fn get_property_key(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<Value, EvalFailure> {
        self.internal_get(object, key, object)
    }

    pub(crate) fn set_data_property_key(
        &mut self,
        object: Value,
        key: PropertyKey,
        value: Value,
    ) -> Result<(), EvalFailure> {
        if !self.internal_set(object, key, value, object)? {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "assign to read only property",
            }));
        }
        Ok(())
    }

    pub(crate) fn set_data_property(
        &mut self,
        object: Value,
        name: &str,
        value: Value,
    ) -> Result<(), EvalFailure> {
        let key = PropertyKey::Named(self.intern_str(name));
        self.set_data_property_key(object, key, value)
    }

    /// `CreateDataProperty` — defines an own data property directly, bypassing
    /// the prototype chain and any inherited setters. Used by JSON.parse and
    /// JSON.stringify where the spec mandates `[[DefineOwnProperty]]` semantics
    /// rather than `[[Set]]`.
    pub(crate) fn create_data_property_key(
        &mut self,
        object: Value,
        key: PropertyKey,
        value: Value,
    ) -> Result<(), EvalFailure> {
        if self.heap_entry_is_proxy_value(object) {
            let defined = self.internal_define_own_property(
                object,
                key,
                crate::intrinsics::builtins::property_descriptor::PropertyDescriptor {
                    value: Some(value),
                    writable: Some(true),
                    enumerable: Some(true),
                    configurable: Some(true),
                    ..Default::default()
                },
            )?;
            if !defined {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Cannot create data property",
                }));
            }
            return Ok(());
        }
        self.define_descriptor(
            object,
            key,
            Property::Data {
                value,
                writable: true,
                enumerable: true,
                configurable: true,
            },
        )
    }

    pub(crate) fn is_callable(&self, value: Value) -> Result<bool, EvalFailure> {
        Ok(!matches!(
            self.callee_kind(value).map_err(EvalFailure::Runtime)?,
            CalleeKind::NotCallable
        ))
    }

    pub(crate) fn box_primitive(&mut self, value: Value) -> Result<Value, EvalFailure> {
        let prototype = match value.decode() {
            Some(Decoded::Boolean(_)) => self.intrinsics.boolean_prototype,
            Some(Decoded::Number(_) | Decoded::Int32(_)) => self.intrinsics.number_prototype,
            Some(Decoded::HeapRef(_)) => match self
                .runtime_slot(value)
                .map_err(EvalFailure::Runtime)?
                .map(|index| &self.heap[index])
            {
                Some(HeapEntry::String(_) | HeapEntry::Rope { .. }) => {
                    self.intrinsics.string_prototype
                }
                Some(HeapEntry::BigInt(_)) => self.intrinsics.builtins.bigint_prototype(),
                Some(HeapEntry::Symbol { .. }) => self.intrinsics.builtins.symbol_prototype(),
                _ => self.intrinsics.object_prototype,
            },
            _ => self.intrinsics.object_prototype,
        };
        self.allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            boxed_primitive: Some(value),
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn value_to_object(&mut self, value: Value) -> Result<Value, EvalFailure> {
        if matches!(
            value.decode(),
            Some(Decoded::Undefined | Decoded::Null | Decoded::Hole | Decoded::Uninitialized)
                | None
        ) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "convert nullish value to object",
            }));
        }
        let heap_primitive = self
            .runtime_slot(value)
            .map_err(EvalFailure::Runtime)?
            .is_some_and(|index| {
                matches!(
                    self.heap[index],
                    HeapEntry::String(_)
                        | HeapEntry::Rope { .. }
                        | HeapEntry::BigInt(_)
                        | HeapEntry::Symbol { .. }
                        | HeapEntry::PrivateName { .. }
                )
            });
        if heap_primitive {
            return self.box_primitive(value);
        }
        if self.is_object(value) {
            return Ok(value);
        }
        self.box_primitive(value)
    }

    /// The string inside a String exotic object.
    pub(super) fn boxed_string(&mut self, index: usize) -> Option<EcmaString> {
        let primitive = match &self.heap[index] {
            HeapEntry::Object {
                boxed_primitive: Some(primitive),
                ..
            } => *primitive,
            _ => return None,
        };
        self.string_value(primitive)
    }

    /// `StringGetOwnProperty`, plus the `length` every String exotic object owns.
    pub(crate) fn string_exotic_property(
        &mut self,
        index: usize,
        key: &PropertyKey,
    ) -> Result<Option<Property>, EvalFailure> {
        let found = self
            .boxed_string(index)
            .and_then(|text| string_own_get(&text, &self.atoms, key));
        let (value, enumerable) = match found {
            Some(Found::Value(length)) => (length, false),
            Some(Found::Text(unit)) => {
                let unit = self
                    .allocate(HeapEntry::String(unit))
                    .map_err(EvalFailure::Runtime)?;
                (unit, true)
            }
            _ => return Ok(None),
        };
        Ok(Some(Property::Data {
            value,
            writable: false,
            enumerable,
            configurable: false,
        }))
    }

    pub(crate) fn unbox_primitive_or_self(&self, value: Value) -> Result<Value, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(value);
        };
        match self.heap[index] {
            HeapEntry::Object {
                boxed_primitive: Some(primitive),
                ..
            } => Ok(primitive),
            _ => Ok(value),
        }
    }

    pub(crate) fn unbox_primitive(
        &self,
        value: Value,
        operation: &'static str,
    ) -> Result<Value, EvalFailure> {
        let unboxed = self.unbox_primitive_or_self(value)?;
        if unboxed == value && self.is_object(value) {
            Err(EvalFailure::Throw(ThrowOrigin::TypeError { operation }))
        } else {
            Ok(unboxed)
        }
    }

    pub(crate) fn current_builtin_id(&self) -> Option<intrinsics::BuiltinId> {
        self.current_builtin_id
    }

    /// The `new.target` value scoped to the currently executing builtin
    /// constructor, or `Value::UNDEFINED` outside builtin construction.
    pub(crate) fn current_new_target(&self) -> Value {
        self.current_new_target
    }

    /// Clears the WeakRef same-job strong roots at an outer ECMAScript job
    /// boundary, refunding their machine-retained byte charge exactly once.
    pub(crate) fn clear_kept_alive_for_job(&mut self) {
        self.refund_machine(
            self.kept_alive
                .len()
                .saturating_mul(std::mem::size_of::<Value>()),
        );
        self.kept_alive.clear();
    }

    /// A thrown error of the intrinsic constructor `id` with `message`, with
    /// the own properties the constructor itself gives a new error.
    pub(crate) fn throw_error(
        &mut self,
        id: intrinsics::BuiltinId,
        message: EcmaString,
    ) -> EvalFailure {
        let object = match self.allocate(HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(self.intrinsics.error_prototype(id)),
            boxed_primitive: None,
            extensible: true,
        }) {
            Ok(value) => value,
            Err(kind) => return EvalFailure::Runtime(kind),
        };
        let name = self.intrinsics.builtins.get(id).name;
        match builtins::initialize_error(self, object, name, Some(&message)) {
            Ok(()) => EvalFailure::ThrowValue(object),
            Err(failure) => failure,
        }
    }

    /// A thrown error object built from the realm's own `constructor`
    /// intrinsic, whatever guest code has since stored in the global binding
    /// of that name.
    pub(crate) fn intrinsic_error(
        &mut self,
        constructor: &str,
        message: EcmaString,
    ) -> EvalFailure {
        let id = self
            .intrinsics
            .builtins
            .id_named(constructor)
            .expect("error constructor is installed");
        self.throw_error(id, message)
    }

    /// The failure of [`Instruction::ThrowIntrinsicError`]: the realm's
    /// intrinsic `kind` error with the module's string constant `message`.
    pub(crate) fn throw_intrinsic_error(
        &mut self,
        module: ModuleId,
        kind: IntrinsicErrorKind,
        message: ConstantId,
    ) -> EvalFailure {
        let message = self.constant_text(module, message).clone();
        self.intrinsic_error(kind.constructor_name(), message)
    }

    pub(crate) fn has_own_property_key(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<bool, EvalFailure> {
        let Some(index) = self.runtime_slot(object).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        Ok(self.own_get(index, key).is_some())
    }

    pub(crate) fn internal_construct(
        &mut self,
        callee: Value,
        arguments: &[Value],
        new_target: Value,
    ) -> Result<Value, EvalFailure> {
        self.call_user_code(
            |machine| machine.dispatch_construct(callee, arguments, new_target),
            Self::keep_temporary,
        )
    }

    pub(super) fn dispatch_construct(
        &mut self,
        callee: Value,
        arguments: &[Value],
        new_target: Value,
    ) -> Result<Value, EvalFailure> {
        match self.callee_kind(callee).map_err(EvalFailure::Runtime)? {
            CalleeKind::Builtin { id } => {
                match self.call_builtin_with_new_target(
                    id,
                    Value::UNDEFINED,
                    arguments,
                    true,
                    new_target,
                )? {
                    intrinsics::BuiltinOutcome::Value(value) => Ok(value),
                    _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "construct",
                    })),
                }
            }
            CalleeKind::Runtime {
                target,
                captures,
                context,
            } => {
                let flags = self.module_code(target.module).functions()
                    [target.function.get() as usize]
                    .flags();
                if !flags.is_constructable {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "construct",
                    }));
                }
                if self.stack_overflows() {
                    return Err(EvalFailure::Throw(STACK_OVERFLOW));
                }
                let object = self.allocate_constructed_receiver(new_target)?;
                let stop_depth = self.frames.len();
                // Native code calling back has no interpreter frame here, and
                // the construction still has to answer with `object`.
                let return_to = Some(ReturnTo {
                    destination: None,
                    call_pc: self.frames.last().map_or(0, |frame| frame.pc),
                    constructed: Some(object),
                });
                self.push_frame(ActivationRequest {
                    target,
                    captures: &captures,
                    context,
                    this_value: object,
                    new_target,
                    arguments,
                    return_to,
                })
                .map_err(|error| EvalFailure::Runtime(error.kind))?;
                self.callback_boundaries.push(stop_depth);
                let result = self.run_loop(stop_depth);
                self.callback_boundaries
                    .pop()
                    .expect("nested constructor callback owns its unwind boundary");
                match result {
                    Ok(None) => self.last_completion.take().ok_or(EvalFailure::Runtime(
                        RuntimeErrorKind::InvalidValue { value: object },
                    )),
                    // With no activation to return to, `complete_frame` hands back
                    // the raw completion, so the receiver rule applies here.
                    Ok(Some(execution)) if self.is_object(execution.value) => Ok(execution.value),
                    Ok(Some(_)) => Ok(object),
                    Err(error) => {
                        self.unwind_frames_to(stop_depth);
                        match error.kind {
                            RuntimeErrorKind::UncaughtThrow { value, origin, .. } => {
                                Err(EvalFailure::ThrowValueOrigin { value, origin })
                            }
                            kind => Err(EvalFailure::Runtime(kind)),
                        }
                    }
                }
            }
            CalleeKind::Bound => {
                let bound = self
                    .flatten_bound(callee, Value::UNDEFINED, arguments, new_target)
                    .map_err(EvalFailure::Runtime)?;
                self.internal_construct(bound.target, &bound.arguments, bound.new_target)
            }
            CalleeKind::Proxy => self.with_proxy_dispatch(|machine| {
                crate::builtins::proxy::construct(machine, callee, arguments, new_target)
            }),
            CalleeKind::ProxyRevoker | CalleeKind::NotCallable => {
                Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "construct",
                }))
            }
        }
    }

    /// `construct_value` is the `new_target = callee` construct entry used by
    /// engine-internal construction; the canonical entry is
    /// [`Machine::internal_construct`].
    pub(crate) fn construct_value(
        &mut self,
        callee: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        self.internal_construct(callee, arguments, callee)
    }

    pub(crate) fn call_value(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        self.call_user_code(
            |machine| machine.dispatch_call(callee, this_value, arguments),
            Self::keep_temporary,
        )
    }

    pub(super) fn dispatch_call(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        let mark = self.builtin_temporaries.len();
        let result = self.dispatch_call_forwarding(callee, this_value, arguments);
        self.release_temporaries(mark);
        result
    }
}
