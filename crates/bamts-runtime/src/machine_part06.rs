use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn read_register(&self, frame: usize, register: u32) -> Value {
        self.frames[frame].registers[register as usize]
    }

    pub(super) fn write_register(&mut self, frame: usize, register: u32, value: Value) {
        self.frames[frame].registers[register as usize] = value;
    }

    pub(super) fn constant_string(&self, id: ConstantId) -> &EcmaString {
        self.constant_text(self.active_module_id(), id)
    }

    pub(super) fn load_constant(
        &mut self,
        id: ConstantId,
        function: usize,
        pc: usize,
    ) -> Result<Value, RuntimeError> {
        self.load_constant_value(self.active_module_id(), id)
            .map_err(|kind| self.error_at(kind, function, pc))
    }

    pub(super) fn allocate(&mut self, entry: HeapEntry) -> Result<Value, RuntimeErrorKind> {
        let bytes = entry.initial_bytes(&self.shapes, &self.atoms);
        self.ensure_allocation_capacity(1, bytes)?;
        self.sync_slot_ledger();
        let index = if let Some(index) = self.gc.free_slots.pop() {
            debug_assert!(index < self.heap.len());
            debug_assert!(index >= self.intrinsic_slots);
            self.heap.fill_vacant(index, entry);
            self.slot_bytes[index] = bytes;
            self.vacant_count -= 1;
            self.gc.young_reused.push(index);
            index
        } else {
            let index = self.heap.len();
            self.heap.push(entry);
            self.slot_bytes.push(bytes);
            index
        };
        self.heap_bytes += bytes;
        let slot = index as u32 + 1;
        let id = SlotId::from_parts(RUNTIME_HEAP_SEGMENT, slot)
            .expect("runtime segment and one-based slot are nonzero");
        self.request_garbage_collection();
        let value = Value::heap_ref(id);
        if self.in_builtin {
            self.builtin_temporaries.push(value);
        }
        Ok(value)
    }

    pub(super) fn live_runtime_slots(&self) -> usize {
        self.heap.len() - self.intrinsic_slots - self.vacant_count
    }

    pub(super) fn request_garbage_collection(&mut self) {
        self.gc
            .request_collection(self.heap_bytes, self.live_runtime_slots());
    }

    pub(super) fn ensure_allocation_capacity(
        &self,
        additional_slots: usize,
        additional_bytes: usize,
    ) -> Result<(), RuntimeErrorKind> {
        let used_slots = self.live_runtime_slots();
        let slots_fit_limit = used_slots
            .checked_add(additional_slots)
            .is_some_and(|total| total <= self.limits.max_heap_slots);
        let slots_fit_value = self
            .heap
            .len()
            .checked_add(additional_slots)
            .is_some_and(|total| total <= u32::MAX as usize);
        if !slots_fit_limit || !slots_fit_value {
            return Err(RuntimeErrorKind::HeapSlotLimitExceeded {
                limit: self.limits.max_heap_slots,
            });
        }
        let bytes_fit = self
            .heap_bytes
            .checked_add(additional_bytes)
            .is_some_and(|total| total <= self.limits.max_heap_bytes);
        if !bytes_fit {
            return Err(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: self.limits.max_heap_bytes,
            });
        }
        Ok(())
    }

    pub(super) fn ensure_object_property_capacity(
        &self,
        property_bytes: usize,
    ) -> Result<(), RuntimeErrorKind> {
        let bytes =
            property_bytes
                .checked_add(1)
                .ok_or(RuntimeErrorKind::HeapByteLimitExceeded {
                    limit: self.limits.max_heap_bytes,
                })?;
        self.ensure_allocation_capacity(1, bytes)
    }
    pub(crate) fn charge_slot(
        &mut self,
        index: usize,
        bytes: usize,
    ) -> Result<(), RuntimeErrorKind> {
        self.sync_slot_ledger();
        let credited = self
            .intrinsic_slot_credits
            .get(index)
            .copied()
            .unwrap_or(0)
            .min(bytes);
        let charged = bytes - credited;
        self.ensure_allocation_capacity(0, charged)?;
        if let Some(credit) = self.intrinsic_slot_credits.get_mut(index) {
            *credit -= credited;
        }
        self.slot_bytes[index] += charged;
        self.heap_bytes += charged;
        self.request_garbage_collection();
        Ok(())
    }

    pub(crate) fn refund_slot(&mut self, index: usize, bytes: usize) {
        self.sync_slot_ledger();
        if let Some(credit) = self.intrinsic_slot_credits.get_mut(index) {
            let refunded = self.slot_bytes[index].min(bytes);
            self.slot_bytes[index] -= refunded;
            self.heap_bytes = self
                .heap_bytes
                .checked_sub(refunded)
                .expect("slot refund cannot exceed heap charge");
            *credit = credit
                .checked_add(bytes - refunded)
                .expect("intrinsic slot credit cannot overflow");
            return;
        }
        debug_assert!(self.slot_bytes[index] >= bytes);
        debug_assert!(self.heap_bytes >= bytes);
        self.slot_bytes[index] = self.slot_bytes[index]
            .checked_sub(bytes)
            .expect("slot refund cannot exceed its charge");
        self.heap_bytes = self
            .heap_bytes
            .checked_sub(bytes)
            .expect("slot refund cannot exceed heap charge");
    }

    pub(super) fn transfer_slot_to_machine(&mut self, index: usize, bytes: usize) {
        self.sync_slot_ledger();
        self.slot_bytes[index] = self.slot_bytes[index]
            .checked_sub(bytes)
            .expect("slot transfer cannot exceed its charge");
        self.machine_bytes = self
            .machine_bytes
            .checked_add(bytes)
            .expect("machine charge cannot overflow");
    }

    pub(super) fn transfer_slot_charge(&mut self, from: usize, to: usize, bytes: usize) {
        self.sync_slot_ledger();
        self.slot_bytes[from] = self.slot_bytes[from]
            .checked_sub(bytes)
            .expect("slot transfer cannot exceed its charge");
        self.slot_bytes[to] = self.slot_bytes[to]
            .checked_add(bytes)
            .expect("slot charge cannot overflow");
    }

    pub(super) fn sync_slot_ledger(&mut self) {
        debug_assert!(self.slot_bytes.len() <= self.heap.len());
        self.slot_bytes.resize(self.heap.len(), 0);
    }

    pub(crate) fn charge_machine(&mut self, bytes: usize) -> Result<(), RuntimeErrorKind> {
        self.ensure_allocation_capacity(0, bytes)?;
        self.machine_bytes += bytes;
        self.heap_bytes += bytes;
        self.request_garbage_collection();
        Ok(())
    }

    pub(super) fn refund_machine(&mut self, bytes: usize) {
        debug_assert!(self.machine_bytes >= bytes);
        debug_assert!(self.heap_bytes >= bytes);
        self.machine_bytes = self
            .machine_bytes
            .checked_sub(bytes)
            .expect("machine refund cannot exceed its charge");
        self.heap_bytes = self
            .heap_bytes
            .checked_sub(bytes)
            .expect("machine refund cannot exceed heap charge");
    }

    #[cfg(test)]
    pub(super) fn assert_heap_ledger(&self) {
        assert_eq!(self.slot_bytes.len(), self.heap.len());
        assert_eq!(
            self.heap_bytes,
            self.machine_bytes + self.slot_bytes.iter().sum::<usize>()
        );
    }

    pub(super) fn runtime_slot(&self, value: Value) -> Result<Option<usize>, RuntimeErrorKind> {
        let Some(decoded) = value.decode() else {
            return Err(RuntimeErrorKind::InvalidValue { value });
        };
        let Decoded::HeapRef(id) = decoded else {
            return Ok(None);
        };
        if id.segment() != RUNTIME_HEAP_SEGMENT {
            return Err(RuntimeErrorKind::InvalidValue { value });
        }
        let index = id.slot() as usize - 1;
        if index >= self.heap.len() || matches!(self.heap[index], HeapEntry::Vacant) {
            return Err(RuntimeErrorKind::InvalidRuntimeHeapReference { slot: id.slot() });
        }
        Ok(Some(index))
    }

    pub(super) fn active_module_id(&self) -> ModuleId {
        self.frames
            .last()
            .map_or(ModuleId::new(0), |frame| frame.module)
    }

    pub(crate) fn load_global(
        &mut self,
        module: ModuleId,
        name: ConstantId,
    ) -> Result<Option<Value>, EvalFailure> {
        if let Some(cell) = self
            .registry
            .modules
            .get(module.get() as usize)
            .and_then(|instance| instance.constant_cells.get(name.get() as usize))
            .copied()
            .flatten()
        {
            let value = self.registry.cells[cell.0].value;
            if value.is_uninitialized() {
                return Err(self.uninitialized_read());
            }
            return Ok(Some(value));
        }
        let atom = self.global_name_atom(module, name);
        let key = PropertyKey::Named(atom);
        let global = self.context_global.unwrap_or(self.global_object);
        if self.internal_has_property(global, &key)? {
            return self.get_property_key(global, &key).map(Some);
        }
        self.missing_global = Some(self.resolve_atom(atom).clone());
        Ok(None)
    }

    /// `PutValue` on an unresolvable reference in strict code: a declarative
    /// global binding or any property the global object has, inherited ones
    /// included, is bound. No getter runs; a binding in its temporal dead
    /// zone throws the same `ReferenceError` a read would.
    pub(crate) fn require_global_binding(
        &mut self,
        module: ModuleId,
        name: ConstantId,
    ) -> Result<(), EvalFailure> {
        if let Some(cell) = self
            .registry
            .modules
            .get(module.get() as usize)
            .and_then(|instance| instance.constant_cells.get(name.get() as usize))
            .copied()
            .flatten()
        {
            if self.registry.cells[cell.0].value.is_uninitialized() {
                return Err(self.uninitialized_read());
            }
            return Ok(());
        }
        let atom = self.global_name_atom(module, name);
        let key = PropertyKey::Named(atom);
        let global = self.context_global.unwrap_or(self.global_object);
        if self.internal_has_property(global, &key)? {
            return Ok(());
        }
        let name = self.resolve_atom(atom).clone();
        let mut message = EcmaStringBuilder::new();
        for &unit in name.as_units() {
            message.push_unit(unit);
        }
        message.push_utf8(" is not defined");
        Err(self.intrinsic_error("ReferenceError", message.finish()))
    }

    pub(super) fn intern(&mut self, text: EcmaString) -> Atom {
        self.atoms.intern(text)
    }
    /// The atom of a global-name constant. Program load interned every such
    /// name, so this is one lookup by reference; the text is copied only for a
    /// name load did not see.
    pub(super) fn global_name_atom(&mut self, module: ModuleId, name: ConstantId) -> Atom {
        if let Some(atom) = self.atoms.find_text(self.constant_text(module, name)) {
            return atom;
        }
        let text = self.constant_text(module, name).to_owned();
        self.intern(text)
    }
    pub(super) fn intern_str(&mut self, text: &str) -> Atom {
        self.atoms.intern_str(text)
    }
    pub(super) fn resolve_atom(&self, atom: Atom) -> &EcmaString {
        self.atoms.resolve(atom)
    }
    pub(crate) fn computed_property_key(
        &mut self,
        object: Value,
        key: Value,
    ) -> Result<PropertyKey, EvalFailure> {
        if matches!(object.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "access a property of null or undefined",
            }));
        }
        self.observable_property_key(key)
    }

    /// The `[[Prototype]]` a new closure starts with, which depends on its kind.
    pub(crate) fn closure_prototype(&self, module: ModuleId, function: FunctionId) -> Value {
        let flags = self.module_code(module).functions()[function.get() as usize].flags();
        let builtins = &self.intrinsics.builtins;
        match (flags.is_async, flags.is_generator) {
            (false, false) => self.intrinsics.function_prototype,
            (false, true) => builtins.generator_function_prototype(),
            (true, false) => builtins.async_function_prototype(),
            (true, true) => builtins.async_generator_function_prototype(),
        }
    }

    /// The own properties a new closure starts with. A generator function owns
    /// the `prototype` object its kind requires, which the compiler emits only
    /// for constructors; every other property of a closure is materialized on
    /// demand.
    pub(crate) fn closure_properties(
        &mut self,
        module: ModuleId,
        function: FunctionId,
    ) -> Result<PropertyMap, RuntimeErrorKind> {
        let flags = self.module_code(module).functions()[function.get() as usize].flags();
        let mut properties = PropertyMap::default();
        if flags.is_generator {
            let builtins = &self.intrinsics.builtins;
            let parent = if flags.is_async {
                builtins.async_generator_prototype()
            } else {
                builtins.generator_prototype()
            };
            let value = self.allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(parent),
                extensible: true,
                boxed_primitive: None,
            })?;
            let prototype_key = PropertyKey::Named(self.intern_str("prototype"));
            properties.insert(
                &mut self.shapes,
                prototype_key,
                Property::Data {
                    value,
                    writable: true,
                    enumerable: false,
                    configurable: false,
                },
            );
        }
        Ok(properties)
    }

    /// A function's `length` and `name` come from its code until something could
    /// tell that from stored properties: a descriptor read, a key list, a delete or
    /// a redefinition stores them first, ahead of whatever is already stored.
    pub(crate) fn reify_function_properties(&mut self, index: usize) -> Result<(), EvalFailure> {
        let reified = self.intrinsics.builtins.function_reified_key();
        let name_key = PropertyKey::Named(self.intern_str("name"));
        let length_key = PropertyKey::Named(self.intern_str("length"));
        let HeapEntry::Function {
            module,
            function,
            properties,
            ..
        } = &self.heap[index]
        else {
            return Ok(());
        };
        if properties.contains_key(&self.shapes, &reified) {
            return Ok(());
        }
        let metadata = &self.module_code(*module).functions()[function.get() as usize];
        let length = (!properties.contains_key(&self.shapes, &length_key))
            .then(|| number_value(metadata.parameter_count() as f64));
        let name = (!properties.contains_key(&self.shapes, &name_key)).then(|| {
            metadata
                .name()
                .map(|id| self.constant_text(*module, id).clone())
                .unwrap_or_default()
        });
        let name = name
            .map(|text| self.allocate(HeapEntry::String(text)))
            .transpose()
            .map_err(EvalFailure::Runtime)?;
        let mut stored = PropertyMap::default();
        for (key, value) in [(length_key, length), (name_key, name)] {
            if let Some(value) = value {
                stored.insert(
                    &mut self.shapes,
                    key,
                    Property::Data {
                        value,
                        writable: false,
                        enumerable: false,
                        configurable: true,
                    },
                );
            }
        }
        stored.insert(
            &mut self.shapes,
            reified,
            Property::Data {
                value: Value::TRUE,
                writable: false,
                enumerable: false,
                configurable: false,
            },
        );
        let bytes = stored.charge_bytes(&self.shapes, &self.atoms);
        self.charge_slot(index, bytes)
            .map_err(EvalFailure::Runtime)?;
        let HeapEntry::Function { properties, .. } = &mut self.heap[index] else {
            unreachable!("function checked above");
        };
        for (key, property) in std::mem::take(properties).into_entries(&self.shapes) {
            stored.insert(&mut self.shapes, key, property);
        }
        *properties = stored;
        Ok(())
    }

    /// Whether a function is non-strict ECMAScript code.
    pub(crate) fn is_sloppy(&self, module: ModuleId, function: usize) -> bool {
        self.module_code(module).functions()[function]
            .flags()
            .is_sloppy
    }

    /// `OrdinaryCallBindThis` for the running function: a sloppy function sees
    /// the global object for a missing receiver and a wrapper for a primitive.
    /// Callers keep the result so a wrapper keeps its identity. Doing this at
    /// the first read cannot be observed, because `ToObject` runs no user code.
    pub(crate) fn bind_this(
        &mut self,
        module: ModuleId,
        function: usize,
        this_value: Value,
    ) -> Result<Value, EvalFailure> {
        if !self.is_sloppy(module, function) {
            return Ok(this_value);
        }
        if this_value == Value::UNDEFINED || this_value == Value::NULL {
            return Ok(self.context_global.unwrap_or(self.global_object));
        }
        self.value_to_object(this_value)
    }

    /// The value of a `delete` the running function performed. Strict code
    /// must not silently keep a property it asked to remove.
    pub(crate) fn deletion_result(
        &self,
        module: ModuleId,
        function: usize,
        deleted: bool,
    ) -> Result<bool, EvalFailure> {
        if deleted || self.is_sloppy(module, function) {
            return Ok(deleted);
        }
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "delete of an unconfigurable property",
        }))
    }

    pub(crate) fn store_global(
        &mut self,
        module: ModuleId,
        name: ConstantId,
        value: Value,
        sloppy: bool,
    ) -> Result<(), EvalFailure> {
        let cell = self
            .registry
            .modules
            .get(module.get() as usize)
            .and_then(|instance| instance.constant_cells.get(name.get() as usize))
            .copied()
            .flatten();
        if let Some(cell) = cell {
            if self.registry.modules[module.get() as usize].constant_is_import[name.get() as usize]
            {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "assign to immutable module binding",
                }));
            }
            self.registry.cells[cell.0].value = value;
        } else {
            let global = self.context_global.unwrap_or(self.global_object);
            let atom = self.global_name_atom(module, name);
            let key = PropertyKey::Named(atom);
            let stored = self.internal_set(global, key.clone(), value, global)?;
            // This instruction also carries global declarations, whose failure
            // always throws. Only an assignment can fail on an existing
            // property, and sloppy code ignores that; a missing property on a
            // non-extensible global is taken to be a declaration.
            if !stored && !(sloppy && self.has_own_property_key(global, &key)?) {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "assign to read only property",
                }));
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn test_set_global(&mut self, name: &str, value: Value) {
        let global = self.global_object;
        self.set_data_property(global, name, value)
            .expect("test global is writable");
    }

    #[cfg(test)]
    pub(super) fn test_global(&self, name: &str) -> Option<Value> {
        let index = self.runtime_slot(self.global_object).ok()??;
        self.own_data_property(index, name)
    }

    /// Classifies a callee into the shared dispatch categories.
    pub(super) fn callee_kind(&self, callee: Value) -> Result<CalleeKind, RuntimeErrorKind> {
        match self.runtime_slot(callee)? {
            Some(index) => match &self.heap[index] {
                HeapEntry::Function {
                    module,
                    function,
                    captures,
                    context,
                    ..
                } => Ok(CalleeKind::Runtime {
                    target: RuntimeFunction {
                        module: *module,
                        function: *function,
                    },
                    captures: captures.clone(),
                    context: *context,
                }),
                HeapEntry::NativeFunction { callable, .. } => match callable {
                    NativeCallable::Builtin(id) => Ok(CalleeKind::Builtin { id: *id }),
                    NativeCallable::Bound(_) => Ok(CalleeKind::Bound),
                },
                HeapEntry::Proxy { record } => {
                    if record.is_callable() {
                        Ok(CalleeKind::Proxy)
                    } else {
                        Ok(CalleeKind::NotCallable)
                    }
                }
                HeapEntry::ProxyRevoker { .. } => Ok(CalleeKind::ProxyRevoker),
                _ => Ok(CalleeKind::NotCallable),
            },
            None => Ok(CalleeKind::NotCallable),
        }
    }

    pub(crate) fn flatten_bound(
        &self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
        mut new_target: Value,
    ) -> Result<BoundCall, RuntimeErrorKind> {
        let mut target = callee;
        let mut receiver = this_value;
        let mut segments = Vec::new();
        let mut total = arguments.len();
        while let Some(index) = self.runtime_slot(target)? {
            let HeapEntry::NativeFunction {
                callable: NativeCallable::Bound(bound),
                ..
            } = &self.heap[index]
            else {
                break;
            };
            total = total.checked_add(bound.arguments.len()).ok_or(
                RuntimeErrorKind::ArgumentLimitExceeded {
                    limit: self.limits.max_argument_count,
                    requested: u32::MAX,
                },
            )?;
            if total > self.limits.max_argument_count as usize {
                return Err(RuntimeErrorKind::ArgumentLimitExceeded {
                    limit: self.limits.max_argument_count,
                    requested: u32::try_from(total).unwrap_or(u32::MAX),
                });
            }
            segments.push(bound.arguments.as_slice());
            receiver = bound.this_value;
            // BoundFunction [[Construct]]: each wrapper forwards newTarget to its
            // [[BoundTargetFunction]] only when newTarget is the wrapper itself.
            if new_target == target {
                new_target = bound.target;
            }
            target = bound.target;
        }
        let mut flattened = Vec::with_capacity(total);
        for segment in segments.iter().rev() {
            flattened.extend_from_slice(segment);
        }
        flattened.extend_from_slice(arguments);
        Ok(BoundCall {
            target,
            this_value: receiver,
            arguments: flattened,
            new_target,
        })
    }

    /// Materializes a constant into an ABI value, interning strings and bigints
    /// into the slot heap. Shared with the native engine.
    pub(crate) fn load_constant_value(
        &mut self,
        module: ModuleId,
        id: ConstantId,
    ) -> Result<Value, RuntimeErrorKind> {
        match &self.module_code(module).constants()[id.get() as usize] {
            Constant::String(text) => self.allocate(HeapEntry::String(text.clone())),
            Constant::BigInt(value) => self.allocate(HeapEntry::BigInt(value.as_str().to_owned())),
            constant => Ok(constant_value(constant).expect("non-heap constant")),
        }
    }

    /// Reads a call/construct arguments array from a register: it must hold a
    /// runtime array, whose length is capped by `max_argument_count`.
    pub(super) fn read_arguments(
        &self,
        frame: usize,
        register: u32,
    ) -> Result<Vec<Value>, EvalFailure> {
        let value = self.read_register(frame, register);
        self.arguments_from_array(value)
    }

    /// Validates a call/construct arguments array value: it must be a runtime
    /// array whose length is capped by `max_argument_count`, with holes read as
    /// `undefined`. Shared with the native engine.
    pub(super) fn arguments_from_array(&self, arguments: Value) -> Result<Vec<Value>, EvalFailure> {
        match self.runtime_slot(arguments).map_err(EvalFailure::Runtime)? {
            Some(index) => match &self.heap[index] {
                HeapEntry::Array { elements, .. } => {
                    if elements.len() as u64 > u64::from(self.limits.max_argument_count) {
                        return Err(EvalFailure::Runtime(
                            RuntimeErrorKind::ArgumentLimitExceeded {
                                limit: self.limits.max_argument_count,
                                requested: u32::try_from(elements.len()).unwrap_or(u32::MAX),
                            },
                        ));
                    }
                    Ok(elements
                        .iter()
                        .map(|value| {
                            if *value == Value::HOLE {
                                Value::UNDEFINED
                            } else {
                                *value
                            }
                        })
                        .collect())
                }
                _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "call arguments are not an array",
                })),
            },
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "call arguments are not an array",
            })),
        }
    }

    /// Reads a `CreateClosure` captures array: it must hold a runtime array whose
    /// length matches the target function's capture count.
    pub(super) fn read_captures(
        &self,
        frame: usize,
        register: u32,
        function: FunctionId,
    ) -> Result<Vec<Value>, EvalFailure> {
        let value = self.read_register(frame, register);
        self.captures_from_array(self.active_module_id(), value, function)
    }

    /// Validates a `CreateClosure` captures array value: it must be a runtime
    /// array whose length matches the target function's capture count, with
    /// holes read as `undefined`. Shared with the native engine.
    pub(crate) fn captures_from_array(
        &self,
        module: ModuleId,
        captures: Value,
        function: FunctionId,
    ) -> Result<Vec<Value>, EvalFailure> {
        let expected =
            self.module_code(module).functions()[function.get() as usize].capture_count() as usize;
        match self.runtime_slot(captures).map_err(EvalFailure::Runtime)? {
            Some(index) => match &self.heap[index] {
                HeapEntry::Array { elements, .. } => {
                    if elements.len() != expected {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "closure capture array arity",
                        }));
                    }
                    Ok(elements
                        .iter()
                        .map(|value| {
                            if *value == Value::HOLE {
                                Value::UNDEFINED
                            } else {
                                *value
                            }
                        })
                        .collect())
                }
                _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "closure captures are not an array",
                })),
            },
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "closure captures are not an array",
            })),
        }
    }

    /// A strict arguments object poisons `callee`; a sloppy one would name the
    /// function, which a frame does not hold.
    pub(crate) fn arguments_properties(&mut self, sloppy: bool) -> PropertyMap {
        let mut properties = PropertyMap::default();
        if !sloppy {
            let thrower = self.intrinsics.builtins.throw_type_error();
            let atom = self.intern_str("callee");
            properties.insert(
                &mut self.shapes,
                PropertyKey::Named(atom),
                Property::Accessor {
                    getter: Some(thrower),
                    setter: Some(thrower),
                    enumerable: false,
                    configurable: false,
                },
            );
        }
        properties
    }

    pub(crate) fn materialize_arguments(
        &mut self,
        frame: usize,
        function: usize,
        pc: usize,
    ) -> Result<Value, RuntimeError> {
        if let Some(existing) = self.frames[frame].arguments_object {
            return Ok(existing);
        }
        let args = self.frames[frame].args.clone();
        let properties =
            self.arguments_properties(self.is_sloppy(self.frames[frame].module, function));
        let value = self
            .allocate(HeapEntry::Array {
                kind: ArrayElementKind::for_elements(&args),
                elements: args,
                properties,
                prototype: Some(self.intrinsics.array_prototype),
                extensible: true,
                length_writable: true,
            })
            .map_err(|kind| self.error_at(kind, function, pc))?;
        self.frames[frame].arguments_object = Some(value);
        Ok(value)
    }

    pub(super) fn push_frame(
        &mut self,
        request: ActivationRequest<'_>,
    ) -> Result<(), RuntimeError> {
        let target = request.target;
        let return_to = request.return_to;
        let function_index = target.function.get() as usize;
        let metadata = &self.module_code(target.module).functions()[function_index];
        let limit_error = |kind| match (self.frames.last(), return_to) {
            (Some(caller), Some(return_to)) => {
                self.error_at_in_module(kind, caller.module, caller.function, return_to.call_pc)
            }
            (_, None) => self.error_at_in_module(kind, target.module, function_index, 0),
            (None, Some(_)) => unreachable!("a returning frame has a caller"),
        };
        if self.call_depth_exhausted() {
            return Err(limit_error(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            }));
        }
        let next_registers = metadata.register_count() as usize;
        if self.live_registers.saturating_add(next_registers) > self.limits.max_total_registers {
            return Err(limit_error(RuntimeErrorKind::RegisterLimitExceeded {
                limit: self.limits.max_total_registers,
            }));
        }
        let mut frame = Frame::new(metadata, request);
        frame.outer_context = std::mem::replace(&mut self.context_global, request.context);
        self.live_registers += next_registers;
        self.frames.push(frame);
        Ok(())
    }

    pub(crate) fn consume_fuel(&mut self, amount: u64) -> Result<(), RuntimeErrorKind> {
        if self.cancel.is_cancelled() {
            return Err(RuntimeErrorKind::Cancelled);
        }
        if self.fuel < amount {
            self.fuel = 0;
            return Err(RuntimeErrorKind::FuelExhausted {
                limit: self.limits.fuel,
            });
        }
        self.fuel -= amount;
        Ok(())
    }

    /// Refunds fuel pre-charged by [`NativeOps::dispatch`] when a speculative
    /// helper traps with `TRAP_SPECULATION` before performing any operation so
    /// replaying the faulting bytecode instruction in the interpreter charges
    /// once in total.
    pub(crate) fn refund_fuel(&mut self, amount: u64) {
        self.fuel = self.fuel.saturating_add(amount);
    }

    /// Checks the cancellation token at a cooperative checkpoint. Returns
    /// [`RuntimeErrorKind::Cancelled`] when the token has been triggered.
    pub(crate) fn check_cancel(&self) -> Result<(), RuntimeErrorKind> {
        if self.cancel.is_cancelled() {
            Err(RuntimeErrorKind::Cancelled)
        } else {
            Ok(())
        }
    }

    /// Whether a call here passes the guest stack, so that it throws
    /// [`STACK_OVERFLOW`] in place of a new activation.
    pub(crate) fn stack_overflows(&self) -> bool {
        self.frames.len().saturating_add(self.native_depth) >= self.limits.max_stack_depth
            || self.native_stack_overflows()
    }

    /// Whether the native stack here passes [`Limits::max_stack_bytes`]. A builtin
    /// that calls a builtin adds no activation, so only this bounds that path.
    pub(crate) fn native_stack_overflows(&self) -> bool {
        self.native_stack_used() > self.limits.max_stack_bytes
    }

    /// Whether a new activation here ends the run: the host ceiling of
    /// [`Limits::max_call_depth`], or a native stack that is [`STACK_SLACK`] past
    /// the guest stack. Only a path that did not check [`Self::stack_overflows`]
    /// gets that far, and it ends with an error, not with a stack overflow.
    pub(super) fn call_depth_exhausted(&self) -> bool {
        self.frames.len().saturating_add(self.native_depth) >= self.limits.max_call_depth
            || self.native_stack_exhausted()
    }

    pub(super) fn native_stack_exhausted(&self) -> bool {
        self.native_stack_used() > self.limits.max_stack_bytes.saturating_add(STACK_SLACK)
    }

    pub(super) fn native_stack_used(&self) -> usize {
        self.stack_base.saturating_sub(stack_position())
    }

    pub(crate) fn reserve_native_activation(
        &mut self,
        register_count: usize,
    ) -> Result<(), RuntimeErrorKind> {
        if self.call_depth_exhausted() {
            return Err(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            });
        }
        if self.live_registers.saturating_add(register_count) > self.limits.max_total_registers {
            return Err(RuntimeErrorKind::RegisterLimitExceeded {
                limit: self.limits.max_total_registers,
            });
        }
        self.native_depth += 1;
        self.live_registers += register_count;
        Ok(())
    }

    pub(crate) fn release_native_activation(&mut self, register_count: usize) {
        self.native_depth -= 1;
        self.live_registers -= register_count;
    }

    pub(crate) fn reserve_suspended_activation_registers(
        &mut self,
        register_count: usize,
    ) -> Result<(), RuntimeErrorKind> {
        if self.live_registers.saturating_add(register_count) > self.limits.max_total_registers {
            return Err(RuntimeErrorKind::RegisterLimitExceeded {
                limit: self.limits.max_total_registers,
            });
        }
        self.live_registers += register_count;
        Ok(())
    }

    pub(crate) fn release_suspended_activation_registers(&mut self, register_count: usize) {
        self.live_registers -= register_count;
    }

    pub(crate) fn enter_native_generator(&mut self) -> Result<(), RuntimeErrorKind> {
        if self.call_depth_exhausted() {
            return Err(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            });
        }
        self.native_depth += 1;
        Ok(())
    }

    pub(crate) fn leave_native_generator(&mut self) {
        self.native_depth -= 1;
    }

    /// Charges one `native_depth` slot for a proxy dispatch hop. Proxy-to-proxy
    /// forwarding never grows `frames.len()`, so without this charge a deep
    /// chain of transparent proxies would exhaust the process stack while the
    /// `frames.len() + native_depth` ceiling still had room.
    pub(crate) fn enter_proxy_dispatch(&mut self) -> Result<(), EvalFailure> {
        if self.stack_overflows() {
            return Err(EvalFailure::Throw(STACK_OVERFLOW));
        }
        if self.call_depth_exhausted() {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            }));
        }
        self.native_depth += 1;
        Ok(())
    }

    pub(crate) fn leave_proxy_dispatch(&mut self) {
        self.native_depth -= 1;
    }

    /// Runs `f` with one proxy-dispatch slot charged, releasing it on both the
    /// `Ok` and `Err` paths. Every proxy entry is `Result`-based, so no
    /// unwinding is relied upon and depth accounting stays balanced.
    pub(crate) fn with_proxy_dispatch<T>(
        &mut self,
        f: impl FnOnce(&mut Machine<'a, H>) -> Result<T, EvalFailure>,
    ) -> Result<T, EvalFailure> {
        self.enter_proxy_dispatch()?;
        let result = self.with_temporaries(f);
        self.leave_proxy_dispatch();
        result
    }

    /// Runs native code that holds values in Rust locals across user code,
    /// keeping what it allocates and what user code returns to it rooted.
    pub(crate) fn with_temporaries<T>(&mut self, body: impl FnOnce(&mut Machine<'a, H>) -> T) -> T {
        if self.in_builtin {
            return body(self);
        }
        self.in_builtin = true;
        let mark = self.builtin_temporaries.len();
        let floor = std::mem::replace(&mut self.results_floor, self.callback_results.len());
        let result = body(self);
        self.callback_results.truncate(self.results_floor);
        self.results_floor = floor;
        self.builtin_temporaries.truncate(mark);
        self.in_builtin = false;
        result
    }

    /// Roots values for native code outside a builtin; `release_temporaries`
    /// with the returned mark ends that.
    pub(crate) fn hold_temporaries(&mut self, values: &[Value]) -> usize {
        let mark = self.builtin_temporaries.len();
        self.builtin_temporaries.extend_from_slice(values);
        mark
    }

    pub(crate) fn release_temporaries(&mut self, mark: usize) {
        self.builtin_temporaries.truncate(mark);
    }

    /// Roots a call that a builtin forwarded. `apply` and `Reflect.apply` read
    /// their list into a Rust vector, and with the end of the builtin nothing
    /// else keeps those values. The next builtin can run user code, and it
    /// expects its caller to root what it is given.
    pub(crate) fn hold_forwarded_call(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) {
        self.builtin_temporaries.extend([callee, this_value]);
        self.builtin_temporaries.extend_from_slice(arguments);
    }

    /// Keeps a value a builtin just received until that builtin returns.
    pub(crate) fn keep_temporary(&mut self, value: Value) {
        if self.in_builtin && matches!(value.decode(), Some(Decoded::HeapRef(_))) {
            self.builtin_temporaries.push(value);
        }
    }

    pub(super) fn keep_callback_result(&mut self, value: Value) {
        if !self.in_builtin || !matches!(value.decode(), Some(Decoded::HeapRef(_))) {
            return;
        }
        if self.callback_results.len() - self.results_floor == RECENT_CALLBACK_RESULTS {
            self.callback_results.remove(self.results_floor);
        }
        self.callback_results.push(value);
    }

    /// Runs user code for a builtin, which holds the result in a Rust local.
    pub(super) fn call_user_code(
        &mut self,
        call: impl FnOnce(&mut Machine<'a, H>) -> Result<Value, EvalFailure>,
        keep: fn(&mut Self, Value),
    ) -> Result<Value, EvalFailure> {
        let in_builtin = std::mem::replace(&mut self.in_builtin, false);
        let result = call(self);
        self.in_builtin = in_builtin;
        match &result {
            Ok(value)
            | Err(EvalFailure::ThrowValue(value) | EvalFailure::ThrowValueOrigin { value, .. }) => {
                keep(self, *value);
            }
            Err(_) => {}
        }
        result
    }

    /// `call_value` for a loop over a user callback that is done with each result
    /// before the next call: `forEach`, `map`, `reduce` and their like. Only
    /// such a loop may use this; anything collecting results needs `call_value`.
    pub(crate) fn call_callback(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        self.call_user_code(
            |machine| machine.dispatch_call(callee, this_value, arguments),
            Self::keep_callback_result,
        )
    }

    /// Answers whether `value` has `[[Construct]]`. Builtin callees consult the
    /// realm's registration metadata (`BuiltinTable::is_constructable`), bound
    /// callees recurse into their target, runtime closures consult the
    /// compiler-emitted `FunctionFlags::is_constructable` bit, and proxies
    /// answer from the snapshot `ProxyCreate` took of their target.
    /// Whether `value` is a non-strict `function`, the one kind of function that
    /// the specification lets an implementation give `caller` and `arguments`.
    pub(crate) fn is_sloppy_ordinary_function(&self, value: Value) -> Result<bool, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        let HeapEntry::Function {
            module, function, ..
        } = &self.heap[index]
        else {
            return Ok(false);
        };
        let flags = self.module_code(*module).functions()[function.get() as usize].flags();
        Ok(flags.is_sloppy && flags.is_constructable && !flags.is_async && !flags.is_generator)
    }

    pub(crate) fn is_constructor(&self, value: Value) -> Result<bool, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        match &self.heap[index] {
            HeapEntry::Function {
                module, function, ..
            } => {
                let flags = self.module_code(*module).functions()[function.get() as usize].flags();
                Ok(flags.is_constructable)
            }
            HeapEntry::NativeFunction { callable, .. } => match callable {
                NativeCallable::Builtin(id) => Ok(self.intrinsics.builtins.is_constructable(*id)),
                NativeCallable::Bound(bound) => self.is_constructor(bound.target),
            },
            HeapEntry::Proxy { record } => Ok(record.is_constructor()),
            _ => Ok(false),
        }
    }

    /// Whether `value` is a `HeapEntry::Proxy` (the dispatch head; revokers are
    /// ordinary callable objects, not proxies).
    pub(crate) fn heap_entry_is_proxy_value(&self, value: Value) -> bool {
        matches!(
            self.runtime_slot(value),
            Ok(Some(index)) if matches!(self.heap[index], HeapEntry::Proxy { .. })
        )
    }

    pub(super) fn execute_call(&mut self, request: CallRequest<'_>) -> Result<(), RuntimeError> {
        let mark = self.builtin_temporaries.len();
        let result = self.execute_call_forwarding(request);
        self.release_temporaries(mark);
        result
    }
}
