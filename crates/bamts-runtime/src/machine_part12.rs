use super::*;

impl<'a, H: Host> Machine<'a, H> {
    /// Resolves the awaited value through Promise resolution and attaches the
    /// two direct resume reactions that point only at the activation record. An
    /// already-settled Promise costs exactly one microtask tick.
    pub(super) fn await_promise(
        &mut self,
        awaited: Value,
        record: Value,
    ) -> Result<(), EvalFailure> {
        let promise = self.promise_resolve(awaited)?;
        let index = self
            .runtime_slot(promise)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: promise,
            }))?;
        let settled = match &self.heap[index] {
            HeapEntry::Promise {
                state: PromiseState::Pending { .. },
                ..
            } => None,
            HeapEntry::Promise {
                state: PromiseState::Fulfilled { value },
                ..
            } => Some((true, *value, ThrowOrigin::Bytecode)),
            HeapEntry::Promise {
                state: PromiseState::Rejected { reason, origin },
                ..
            } => Some((false, *reason, *origin)),
            _ => {
                return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                    value: promise,
                }));
            }
        };
        if let Some((fulfilled, value, origin)) = settled {
            self.ensure_microtask_capacity(1)
                .map_err(EvalFailure::Runtime)?;
            let reaction = if fulfilled {
                PromiseReaction::AsyncFulfill {
                    activation: record,
                    context: self.context_global,
                }
            } else {
                PromiseReaction::AsyncReject {
                    activation: record,
                    context: self.context_global,
                }
            };
            self.microtasks
                .push_back(QueuedMicrotask::uncharged(MicrotaskJob::Reaction {
                    reaction,
                    value,
                    origin,
                }));
            return Ok(());
        }
        self.charge_promise_reactions(index, 2)?;
        let context = self.context_global;
        let HeapEntry::Promise {
            state:
                PromiseState::Pending {
                    fulfill_reactions,
                    reject_reactions,
                },
            ..
        } = &mut self.heap[index]
        else {
            unreachable!("pending Promise state was checked before reaction registration");
        };
        fulfill_reactions.push(PromiseReaction::AsyncFulfill {
            activation: record,
            context,
        });
        reject_reactions.push(PromiseReaction::AsyncReject {
            activation: record,
            context,
        });
        Ok(())
    }

    pub(super) fn create_async_activation(
        &mut self,
        promise: Value,
        module: Option<ModuleId>,
    ) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::AsyncActivation {
            activation: None,
            promise,
            module,
            completion: None,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(super) fn store_async_module_completion(
        &mut self,
        record: Value,
        completed: Option<Result<Execution, RuntimeError>>,
    ) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(record)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: record,
            }))?;
        let HeapEntry::AsyncActivation {
            module, completion, ..
        } = &mut self.heap[index]
        else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: record,
            }));
        };
        if module.is_none() {
            return Ok(());
        }
        let completed = completed.ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
            value: record,
        }))?;
        if completion.is_some() {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: record,
            }));
        }
        *completion = Some(completed);
        Ok(())
    }

    pub(super) fn store_async_activation(
        &mut self,
        record: Value,
        activation: SuspendedActivation,
    ) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(record)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: record,
            }))?;
        let HeapEntry::AsyncActivation {
            activation: slot, ..
        } = &mut self.heap[index]
        else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: record,
            }));
        };
        *slot = Some(activation);
        Ok(())
    }

    /// Takes the one suspended activation out of the record, making resume
    /// one-shot. A second take (a second resume) is a hard invalid-state error.
    pub(super) fn take_async_activation(
        &mut self,
        record: Value,
    ) -> Result<SuspendedActivation, RuntimeErrorKind> {
        let index = self
            .runtime_slot(record)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })?;
        let HeapEntry::AsyncActivation {
            activation: slot, ..
        } = &mut self.heap[index]
        else {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        };
        slot.take()
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })
    }

    pub(super) fn async_activation_promise(
        &self,
        record: Value,
    ) -> Result<Value, RuntimeErrorKind> {
        let index = self
            .runtime_slot(record)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })?;
        let HeapEntry::AsyncActivation { promise, .. } = &self.heap[index] else {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        };
        Ok(*promise)
    }

    pub(super) fn async_activation_module(
        &self,
        record: Value,
    ) -> Result<Option<ModuleId>, RuntimeErrorKind> {
        let index = self
            .runtime_slot(record)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })?;
        let HeapEntry::AsyncActivation { module, .. } = &self.heap[index] else {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        };
        Ok(*module)
    }

    pub(super) fn take_async_module_completion(
        &mut self,
        record: Value,
        module: ModuleId,
    ) -> Result<Result<Execution, RuntimeError>, RuntimeErrorKind> {
        let index = self
            .runtime_slot(record)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })?;
        let HeapEntry::AsyncActivation {
            module: owner,
            completion,
            ..
        } = &mut self.heap[index]
        else {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        };
        if *owner != Some(module) {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        }
        completion
            .take()
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })
    }

    pub(crate) fn iterator_result(
        &mut self,
        value: Value,
        done: bool,
    ) -> Result<Value, EvalFailure> {
        let result = self
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(self.intrinsics.object_prototype),
                boxed_primitive: None,
                extensible: true,
            })
            .map_err(EvalFailure::Runtime)?;
        let value_key = PropertyKey::Named(self.intern_str("value"));
        self.create_data_property_key(result, value_key, value)?;
        let done_key = PropertyKey::Named(self.intern_str("done"));
        self.create_data_property_key(result, done_key, Value::boolean(done))?;
        Ok(result)
    }

    // ---- iterators ---------------------------------------------------------

    pub(super) fn create_iterator(
        &mut self,
        src: Value,
        kind: IteratorKind,
    ) -> Result<Value, EvalFailure> {
        if kind == IteratorKind::Keys {
            let state = self.for_in_iterator_state(src)?;
            return self
                .allocate(HeapEntry::Iterator {
                    state: IteratorState::Keys(state),
                })
                .map_err(EvalFailure::Runtime);
        }

        let (method, from_sync) = match kind {
            IteratorKind::Async => {
                let key =
                    self.property_key_from_value(self.intrinsics.builtins.symbol_async_iterator())?;
                let method = self.get_property_key(src, &key)?;
                if matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
                    let key =
                        self.property_key_from_value(self.intrinsics.builtins.symbol_iterator())?;
                    (self.get_property_key(src, &key)?, true)
                } else {
                    (method, false)
                }
            }
            IteratorKind::Sync => {
                let key =
                    self.property_key_from_value(self.intrinsics.builtins.symbol_iterator())?;
                (self.get_property_key(src, &key)?, false)
            }
            IteratorKind::Keys => unreachable!("key iteration returns before method lookup"),
        };
        if !self.is_callable(method)? {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "value is not iterable",
            }));
        }
        let iterator = self.call_value(method, src, &[])?;
        if !self.is_object(iterator) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator method returned a non-object",
            }));
        }
        let next = self.get_named_property(iterator, "next")?;
        if from_sync {
            self.create_async_from_sync_iterator(iterator, next)
        } else {
            self.create_protocol_iterator(iterator, next)
        }
    }

    pub(crate) fn create_protocol_iterator(
        &mut self,
        iterator: Value,
        next: Value,
    ) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::Iterator {
            state: IteratorState::Protocol { iterator, next },
        })
        .map_err(EvalFailure::Runtime)
    }

    /// Allocates the async-from-sync adapter record (ECMA-262 27.1.5) for an
    /// async iterator lookup that fell back to `Symbol.iterator`.
    pub(crate) fn create_async_from_sync_iterator(
        &mut self,
        iterator: Value,
        next: Value,
    ) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::AsyncFromSync {
            iterator,
            next,
            properties: PropertyMap::default(),
            prototype: Some(
                self.intrinsics
                    .builtins
                    .async_from_sync_iterator_prototype(),
            ),
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(super) fn own_property_keys(
        &mut self,
        src: Value,
    ) -> Result<Vec<PropertyKey>, EvalFailure> {
        match self.runtime_slot(src).map_err(EvalFailure::Runtime)? {
            Some(index) => match &self.heap[index] {
                HeapEntry::Proxy { .. } => Ok(Vec::new()),
                HeapEntry::ProxyRevoker { properties, .. } => {
                    Ok(ordered_property_keys(properties, &self.shapes, &self.atoms))
                }
                HeapEntry::TypedArray { properties, .. } => {
                    let length = self.typed_array_length_at(index).unwrap_or_default();
                    let ordered = ordered_property_keys(properties, &self.shapes, &self.atoms);
                    let filtered: Vec<PropertyKey> = ordered
                        .into_iter()
                        .filter(|key| match key {
                            PropertyKey::Named(atom) => {
                                typedarray::typed_array_index(self.atoms.resolve(*atom)).is_none()
                            }
                            _ => true,
                        })
                        .collect();
                    let mut keys = Vec::with_capacity(length.saturating_add(filtered.len()));
                    for i in 0..length {
                        keys.push(PropertyKey::Named(self.intern_str(&i.to_string())));
                    }
                    keys.extend(filtered);
                    Ok(keys)
                }
                HeapEntry::Object { properties, .. }
                | HeapEntry::WeakRef { properties, .. }
                | HeapEntry::FinalizationRegistry { properties, .. }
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
                | HeapEntry::Promise { properties, .. }
                | HeapEntry::DisposableStack { properties, .. }
                | HeapEntry::Timeout { properties, .. }
                | HeapEntry::ArrayBuffer { properties, .. }
                | HeapEntry::SharedArrayBuffer { properties, .. }
                | HeapEntry::DataView { properties, .. } => {
                    Ok(ordered_property_keys(properties, &self.shapes, &self.atoms))
                }
                HeapEntry::Array {
                    elements,
                    properties,
                    ..
                } => {
                    let holes: Vec<usize> = elements
                        .iter()
                        .enumerate()
                        .filter(|(_, element)| **element != Value::HOLE)
                        .map(|(offset, _)| offset)
                        .collect();
                    let ordered = ordered_property_keys(properties, &self.shapes, &self.atoms);
                    let mut suffix = Vec::new();
                    let mut extra: Vec<(usize, PropertyKey)> = Vec::new();
                    for key in ordered {
                        let offset_opt = match key {
                            PropertyKey::Named(atom) => self.atoms.array_index(atom),
                            _ => None,
                        };
                        match offset_opt {
                            Some(offset) => {
                                let offset_usize = offset as usize;
                                if elements
                                    .get(offset_usize)
                                    .is_some_and(|element| *element != Value::HOLE)
                                {
                                    continue;
                                }
                                extra.push((offset_usize, key));
                            }
                            None => suffix.push(key),
                        }
                    }
                    let mut indices: Vec<(usize, PropertyKey)> =
                        Vec::with_capacity(holes.len().saturating_add(extra.len()));
                    for offset in holes {
                        indices.push((
                            offset,
                            PropertyKey::Named(self.intern_str(&offset.to_string())),
                        ));
                    }
                    indices.extend(extra);
                    indices.sort_unstable_by_key(|(offset, _)| *offset);
                    let length = PropertyKey::Named(self.intern_str("length"));
                    Ok(indices
                        .into_iter()
                        .map(|(_, key)| key)
                        .chain(std::iter::once(length))
                        .chain(suffix)
                        .collect())
                }
                HeapEntry::String(_) | HeapEntry::Rope { .. } => {
                    let len = self.string_len(index);
                    let mut keys = Vec::with_capacity(len);
                    for i in 0..len {
                        keys.push(PropertyKey::Named(self.intern_str(&i.to_string())));
                    }
                    Ok(keys)
                }
                HeapEntry::ModuleNamespace { module } => {
                    let module_id = *module;
                    let mut names: Vec<EcmaString> = self
                        .program_module(module_id)
                        .exports
                        .iter()
                        .map(|export| self.constant_text(module_id, export.name).clone())
                        .collect();
                    names.sort();
                    let mut keys = Vec::with_capacity(names.len());
                    for name in names {
                        keys.push(PropertyKey::Named(self.intern(name)));
                    }
                    Ok(keys)
                }
                HeapEntry::ExternalModuleNamespace { specifier } => {
                    let spec = specifier.clone();
                    let names: Vec<EcmaString> = self.registry.external[&spec]
                        .exports
                        .keys()
                        .cloned()
                        .collect();
                    let mut keys = Vec::with_capacity(names.len());
                    for name in names {
                        keys.push(PropertyKey::Named(self.intern(name)));
                    }
                    Ok(keys)
                }
                HeapEntry::ProcessEnv { .. } => {
                    let raw_keys = self.host.env_keys();
                    let mut indexed: Vec<(u32, String)> = Vec::new();
                    let mut named: Vec<String> = Vec::new();
                    for name in raw_keys {
                        if let Some(index) = array_index(&EcmaString::encode(&name)) {
                            indexed.push((index, name));
                        } else {
                            named.push(name);
                        }
                    }
                    indexed.sort_unstable_by_key(|(index, _)| *index);
                    let mut keys = Vec::with_capacity(indexed.len().saturating_add(named.len()));
                    for (_, name) in indexed {
                        keys.push(PropertyKey::Named(self.intern_str(&name)));
                    }
                    for name in named {
                        keys.push(PropertyKey::Named(self.intern_str(&name)));
                    }
                    Ok(keys)
                }
                HeapEntry::BigInt(_)
                | HeapEntry::Symbol { .. }
                | HeapEntry::PrivateName { .. }
                | HeapEntry::HashState { .. }
                | HeapEntry::Iterator { .. }
                | HeapEntry::PromiseResolver { .. }
                | HeapEntry::PromiseAll { .. }
                | HeapEntry::AsyncActivation { .. }
                | HeapEntry::PromiseAllElement { .. } => Ok(Vec::new()),
                HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
            },
            None => Ok(Vec::new()),
        }
    }

    pub(super) fn own_property_is_enumerable(
        &mut self,
        src: Value,
        key: &PropertyKey,
    ) -> Result<bool, EvalFailure> {
        let Some(index) = self.runtime_slot(src).map_err(EvalFailure::Runtime)? else {
            return Ok(false);
        };
        if matches!(self.heap[index], HeapEntry::Proxy { .. })
            && !matches!(key, PropertyKey::Private(_))
        {
            return Ok(self
                .internal_get_own_property(src, key)?
                .is_some_and(|descriptor| descriptor.enumerable == Some(true)));
        }
        if let Some(text) = self.boxed_string(index)
            && string_has_index(&text, &self.atoms, key)
        {
            return Ok(true);
        }
        Ok(match &self.heap[index] {
            HeapEntry::Array {
                elements,
                properties,
                ..
            } => properties.get(&self.shapes, key).map_or_else(
                || {
                    key.as_string(&self.atoms).is_some_and(|name| {
                        array_index(name).is_some_and(|offset| {
                            elements
                                .get(offset as usize)
                                .is_some_and(|element| *element != Value::HOLE)
                        })
                    })
                },
                Property::enumerable,
            ),
            HeapEntry::String(_) | HeapEntry::Rope { .. } => {
                let text = self.flat_string(index);
                string_has_index(&text, &self.atoms, key)
            }
            HeapEntry::TypedArray { properties, .. } => {
                properties.get(&self.shapes, key).map_or_else(
                    || {
                        key.as_string(&self.atoms)
                            .and_then(typedarray::typed_array_index)
                            .flatten()
                            .is_some_and(|offset| {
                                self.typed_array_length_at(index)
                                    .is_some_and(|length| offset < length)
                            })
                    },
                    Property::enumerable,
                )
            }
            HeapEntry::ModuleNamespace { .. } | HeapEntry::ExternalModuleNamespace { .. } => {
                matches!(key, PropertyKey::Named(_))
            }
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
            | HeapEntry::Promise { properties, .. }
            | HeapEntry::WeakRef { properties, .. }
            | HeapEntry::FinalizationRegistry { properties, .. }
            | HeapEntry::DisposableStack { properties, .. }
            | HeapEntry::Timeout { properties, .. }
            | HeapEntry::ArrayBuffer { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. }
            | HeapEntry::DataView { properties, .. } => properties
                .get(&self.shapes, key)
                .is_some_and(Property::enumerable),
            HeapEntry::ProcessEnv { .. } => match key {
                PropertyKey::Named(atom) => self
                    .atoms
                    .utf8(*atom)
                    .is_some_and(|name| self.host.env(name).is_some()),
                _ => false,
            },
            _ => false,
        })
    }

    pub(super) fn enumerable_keys(&mut self, src: Value) -> Result<Vec<EcmaString>, EvalFailure> {
        let mut names = Vec::new();
        for key in self.internal_own_property_keys(src)? {
            if !self.own_property_is_enumerable(src, &key)? {
                continue;
            }
            if let PropertyKey::Named(name) = key {
                names.push(self.atoms.resolve(name).clone());
            }
        }
        Ok(names)
    }

    /// Builds the initial `for`/`in` state: nullish sources are already
    /// complete, and every other primitive is boxed through `value_to_object`
    /// (ECMA-262 14.7.5.15 step 1-2).
    pub(super) fn for_in_iterator_state(
        &mut self,
        src: Value,
    ) -> Result<ForInIteratorState, EvalFailure> {
        let current = match src.decode() {
            Some(Decoded::Undefined | Decoded::Null) => None,
            _ => Some(self.value_to_object(src)?),
        };
        Ok(ForInIteratorState {
            current,
            object_was_visited: false,
            remaining: VecDeque::new(),
            visited_names: BTreeSet::new(),
            visited_objects: BTreeSet::new(),
        })
    }

    /// Executes one `for`/`in` step against the Keys iterator at
    /// `iterator_index`, returning the next enumerable string key, or `None`
    /// once traversal is exhausted. All state stays in the heap entry so the
    /// current object remains traced while proxy traps run user code.
    pub(super) fn for_in_next(
        &mut self,
        iterator_index: usize,
    ) -> Result<Option<EcmaString>, EvalFailure> {
        loop {
            let Some(current) = self.for_in_current(iterator_index)? else {
                return Ok(None);
            };
            if !self.for_in_enter_level(iterator_index, current)? {
                // A repeated object slot means a malformed prototype cycle;
                // traversal stops safely instead of looping unboundedly.
                return Ok(None);
            }
            while let Some((name, shadowed)) = self.for_in_pop_name(iterator_index)? {
                if shadowed {
                    continue;
                }
                let key = PropertyKey::Named(self.intern(name.clone()));
                match self.internal_get_own_property(current, &key)? {
                    // Deleted before its visit: the name does not enter
                    // visited_names, so an inherited name may still surface.
                    None => {}
                    Some(descriptor) if descriptor.enumerable == Some(true) => {
                        self.for_in_record_name(iterator_index, name.clone())?;
                        return Ok(Some(name));
                    }
                    // Present but non-enumerable: recorded so it shadows the
                    // same name on farther prototypes, but never yielded.
                    Some(_) => self.for_in_record_name(iterator_index, name)?,
                }
            }
            let prototype = self.internal_get_prototype_of(current)?;
            match &mut self.heap[iterator_index] {
                HeapEntry::Iterator {
                    state: IteratorState::Keys(state),
                } => {
                    state.current = prototype;
                    state.object_was_visited = false;
                }
                _ => {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "iterator next on non-iterator",
                    }));
                }
            }
        }
    }

    pub(super) fn for_in_current(
        &self,
        iterator_index: usize,
    ) -> Result<Option<Value>, EvalFailure> {
        match &self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(state),
            } => Ok(state.current),
            _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            })),
        }
    }

    /// Claims the current object's slot and snapshots its string own keys once
    /// per level. Returns `false` when the slot was already visited, marking
    /// the iterator complete.
    pub(super) fn for_in_enter_level(
        &mut self,
        iterator_index: usize,
        current: Value,
    ) -> Result<bool, EvalFailure> {
        let already_entered = match &self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(state),
            } => state.object_was_visited,
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "iterator next on non-iterator",
                }));
            }
        };
        if already_entered {
            return Ok(true);
        }
        let unvisited = match self.runtime_slot(current).map_err(EvalFailure::Runtime)? {
            Some(slot) => match &mut self.heap[iterator_index] {
                HeapEntry::Iterator {
                    state: IteratorState::Keys(state),
                } => {
                    if state.visited_objects.insert(slot) {
                        true
                    } else {
                        // Repeated object slot: a malformed prototype cycle.
                        state.current = None;
                        false
                    }
                }
                _ => false,
            },
            None => false,
        };
        if !unvisited {
            return Ok(false);
        }
        let keys = self.internal_own_property_keys(current)?;
        let names: VecDeque<EcmaString> = keys
            .into_iter()
            .filter_map(|key| match key {
                PropertyKey::Named(name) => Some(self.atoms.resolve(name).clone()),
                PropertyKey::Symbol(_) | PropertyKey::Private(_) => None,
            })
            .collect();
        match &mut self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(state),
            } => {
                state.object_was_visited = true;
                state.remaining = names;
                Ok(true)
            }
            _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            })),
        }
    }

    /// Pops the next pending name of the current level together with whether
    /// a nearer level already decided it (`visited_names`).
    pub(super) fn for_in_pop_name(
        &mut self,
        iterator_index: usize,
    ) -> Result<Option<(EcmaString, bool)>, EvalFailure> {
        match &mut self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(state),
            } => Ok(match state.remaining.pop_front() {
                Some(name) => {
                    let shadowed = state.visited_names.contains(&name);
                    Some((name, shadowed))
                }
                None => None,
            }),
            _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            })),
        }
    }

    pub(super) fn for_in_record_name(
        &mut self,
        iterator_index: usize,
        name: EcmaString,
    ) -> Result<(), EvalFailure> {
        match &mut self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(state),
            } => {
                state.visited_names.insert(name);
                Ok(())
            }
            _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            })),
        }
    }

    pub(super) fn iterator_next(&mut self, iterator: Value) -> Result<(bool, Value), EvalFailure> {
        // Fused sync consumption reads the raw result directly; the
        // async-from-sync adapter wraps only the `for await` step path.
        let result = match self.prepare_iterator_next(iterator)? {
            IteratorNextPrepared::Ready { done, value } => self.iterator_result(value, done)?,
            IteratorNextPrepared::Call { callee, this_value }
            | IteratorNextPrepared::AsyncFromSyncCall { callee, this_value } => {
                self.call_value(callee, this_value, &[])?
            }
        };
        self.iterator_result_parts(result)
    }

    /// Spec `IteratorNext`: performs the `next()` call (or takes the recorded
    /// key of a Keys iterator) and returns the raw result with NO object
    /// check. `for await` needs the raw Promise before awaiting it.
    pub(crate) fn iterator_step(&mut self, iterator: Value) -> Result<Value, EvalFailure> {
        match self.prepare_iterator_next(iterator)? {
            IteratorNextPrepared::Ready { done, value } => self.iterator_result(value, done),
            IteratorNextPrepared::Call { callee, this_value } => {
                self.call_value(callee, this_value, &[])
            }
            IteratorNextPrepared::AsyncFromSyncCall { callee, this_value } => {
                let result = self.call_value(callee, this_value, &[]);
                self.async_from_sync_continuation(this_value, result)
            }
        }
    }

    /// Spec `IteratorComplete` + `IteratorValue`: an iterator result that is
    /// not an Object is a TypeError, otherwise reads `done` (truthiness) and
    /// `value`. A done result carries `undefined` for the value, matching the
    /// fused sync path's behaviour.
    pub(crate) fn iterator_result_parts(
        &mut self,
        result: Value,
    ) -> Result<(bool, Value), EvalFailure> {
        if !self.is_object(result) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator result is not an object",
            }));
        }
        let done = self.get_named_property(result, "done")?;
        if self.truthy(done) {
            return Ok((true, Value::UNDEFINED));
        }
        let value = self.get_named_property(result, "value")?;
        self.keep_temporary(value);
        Ok((false, value))
    }

    /// ECMA-262 27.1.5.2.2 `AsyncFromSyncIteratorContinuation`: parses the
    /// raw sync iterator-result object before any await, PromiseResolves only
    /// its `value`, and settles a derived step promise with a freshly built
    /// `{ value: unwrapped, done }` result. The raw result object itself is
    /// never assimilated. A failed synchronous step closes the sync iterator;
    /// rejection while unwrapping its value propagates without closing. Shared
    /// by the interpreter and native helper path so every backend agrees.
    pub(crate) fn async_from_sync_iterator_method(
        &mut self,
        adapter: Value,
        operation: vm::generator_async::GeneratorOperation,
        value: Value,
    ) -> Result<Value, EvalFailure> {
        let carrier = self
            .runtime_slot(adapter)
            .map_err(EvalFailure::Runtime)?
            .and_then(|index| match &self.heap[index] {
                HeapEntry::AsyncFromSync { iterator, next, .. } => Some((*iterator, *next)),
                _ => None,
            });
        let Some((iterator, next)) = carrier else {
            let rejected = self.create_promise()?;
            self.reject_promise(
                rejected,
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "AsyncFromSyncIterator method called on incompatible receiver",
                },
            )
            .map_err(EvalFailure::Runtime)?;
            return Ok(rejected);
        };
        let method = match operation {
            vm::generator_async::GeneratorOperation::Next => next,
            vm::generator_async::GeneratorOperation::Return => {
                self.get_named_property(iterator, "return")?
            }
            vm::generator_async::GeneratorOperation::Throw => {
                self.get_named_property(iterator, "throw")?
            }
        };
        if matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            let settled = self.create_promise()?;
            match operation {
                vm::generator_async::GeneratorOperation::Return => {
                    let result = self.iterator_result(value, true)?;
                    self.resolve_promise(settled, result)
                        .map_err(EvalFailure::Runtime)?;
                }
                vm::generator_async::GeneratorOperation::Throw => {
                    self.reject_promise(
                        settled,
                        Value::UNDEFINED,
                        ThrowOrigin::TypeError {
                            operation: "sync iterator has no throw method",
                        },
                    )
                    .map_err(EvalFailure::Runtime)?;
                }
                vm::generator_async::GeneratorOperation::Next => unreachable!(),
            }
            return Ok(settled);
        }
        if !self.is_callable(method)? {
            let rejected = self.create_promise()?;
            self.reject_promise(
                rejected,
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "sync iterator method is not callable",
                },
            )
            .map_err(EvalFailure::Runtime)?;
            return Ok(rejected);
        }
        let result = self.call_value(method, iterator, &[value]);
        self.async_from_sync_continuation(iterator, result)
    }

    pub(crate) fn async_from_sync_continuation(
        &mut self,
        sync_iterator: Value,
        result: Result<Value, EvalFailure>,
    ) -> Result<Value, EvalFailure> {
        let derived = self.create_promise()?;
        match result.and_then(|result| self.async_from_sync_result_parts(result)) {
            Err(failure) => {
                self.close_protocol_iterator_preserving_abrupt(sync_iterator)
                    .map_err(EvalFailure::Runtime)?;
                self.reject_promise_failure(derived, failure)?;
            }
            Ok((done, value)) => {
                let resolved = self.promise_resolve(value)?;
                self.attach_async_from_sync_reactions(derived, resolved, done, sync_iterator)?;
            }
        }
        Ok(derived)
    }

    /// `IteratorComplete` + `IteratorValue` for the async-from-sync adapter:
    /// unlike the fused sync path, `value` is read even when the result is
    /// done, matching the spec continuation.
    pub(super) fn async_from_sync_result_parts(
        &mut self,
        result: Value,
    ) -> Result<(bool, Value), EvalFailure> {
        if !self.is_object(result) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator result is not an object",
            }));
        }
        let done = self.get_named_property(result, "done")?;
        let done = self.truthy(done);
        let value = self.get_named_property(result, "value")?;
        Ok((done, value))
    }

    /// Attaches the two adapter reactions to the PromiseResolved step value,
    /// mirroring `promise_then`'s settled/pending split and its reaction and
    /// microtask charging.
    pub(super) fn attach_async_from_sync_reactions(
        &mut self,
        derived: Value,
        resolved: Value,
        done: bool,
        sync_iterator: Value,
    ) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(resolved)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: resolved,
            }))?;
        let settled = match &self.heap[index] {
            HeapEntry::Promise {
                state: PromiseState::Pending { .. },
                ..
            } => None,
            HeapEntry::Promise {
                state: PromiseState::Fulfilled { value },
                ..
            } => Some((true, *value, ThrowOrigin::Bytecode)),
            HeapEntry::Promise {
                state: PromiseState::Rejected { reason, origin },
                ..
            } => Some((false, *reason, *origin)),
            _ => {
                return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                    value: resolved,
                }));
            }
        };
        if let Some((fulfilled, value, origin)) = settled {
            self.ensure_microtask_capacity(1)
                .map_err(EvalFailure::Runtime)?;
            let reaction = if fulfilled {
                PromiseReaction::AsyncFromSyncFulfill {
                    derived,
                    done,
                    context: self.context_global,
                }
            } else {
                PromiseReaction::AsyncFromSyncReject {
                    derived,
                    sync_iterator,
                    context: self.context_global,
                }
            };
            self.microtasks
                .push_back(QueuedMicrotask::uncharged(MicrotaskJob::Reaction {
                    reaction,
                    value,
                    origin,
                }));
            return Ok(());
        }
        self.charge_promise_reactions(index, 2)?;
        let context = self.context_global;
        let HeapEntry::Promise {
            state:
                PromiseState::Pending {
                    fulfill_reactions,
                    reject_reactions,
                },
            ..
        } = &mut self.heap[index]
        else {
            unreachable!("pending Promise state was checked before reaction registration");
        };
        fulfill_reactions.push(PromiseReaction::AsyncFromSyncFulfill {
            derived,
            done,
            context,
        });
        reject_reactions.push(PromiseReaction::AsyncFromSyncReject {
            derived,
            sync_iterator,
            context,
        });
        Ok(())
    }

    pub(crate) fn prepare_iterator_next(
        &mut self,
        iterator: Value,
    ) -> Result<IteratorNextPrepared, EvalFailure> {
        let iterator_index = self
            .runtime_slot(iterator)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            }))?;
        match &self.heap[iterator_index] {
            HeapEntry::Iterator {
                state: IteratorState::Keys(_),
            } => {
                let stepped = self.for_in_next(iterator_index)?;
                let Some(name) = stepped else {
                    return Ok(IteratorNextPrepared::Ready {
                        done: true,
                        value: Value::UNDEFINED,
                    });
                };
                let value = self
                    .allocate(HeapEntry::String(name))
                    .map_err(EvalFailure::Runtime)?;
                Ok(IteratorNextPrepared::Ready { done: false, value })
            }
            HeapEntry::Iterator {
                state: IteratorState::Protocol { iterator, next },
            } => Ok(IteratorNextPrepared::Call {
                callee: *next,
                this_value: *iterator,
            }),
            HeapEntry::AsyncFromSync { iterator, next, .. } => {
                Ok(IteratorNextPrepared::AsyncFromSyncCall {
                    callee: *next,
                    this_value: *iterator,
                })
            }
            _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator next on non-iterator",
            })),
        }
    }

    pub(crate) fn iterable_values_with_method(
        &mut self,
        source: Value,
        method: Value,
    ) -> Result<Vec<Value>, EvalFailure> {
        if !self.is_callable(method)? {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "value is not iterable",
            }));
        }
        let raw_iterator = self.call_value(method, source, &[])?;
        if !self.is_object(raw_iterator) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "iterator method returned a non-object",
            }));
        }
        let next = self.with_native_roots(&[raw_iterator], |machine| {
            machine.get_named_property(raw_iterator, "next")
        })?;
        let iterator = self.create_protocol_iterator(raw_iterator, next)?;
        self.collect_sync_iterator_values(iterator)
    }

    pub(crate) fn iterable_values(&mut self, source: Value) -> Result<Vec<Value>, EvalFailure> {
        let iterator = self.create_iterator(source, IteratorKind::Sync)?;
        self.collect_sync_iterator_values(iterator)
    }
}
