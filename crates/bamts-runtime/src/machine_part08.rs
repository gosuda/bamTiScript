use super::*;

impl<'a, H: Host> Machine<'a, H> {
    /// [`Machine::dispatch_call`], which releases what this holds for a forward.
    pub(super) fn dispatch_call_forwarding(
        &mut self,
        callee: Value,
        this_value: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        let mut callee = callee;
        let mut this_value = this_value;
        let mut arguments = Cow::Borrowed(arguments);
        loop {
            match self.callee_kind(callee).map_err(EvalFailure::Runtime)? {
                CalleeKind::Builtin { id } => {
                    match self.call_builtin(id, this_value, arguments.as_ref(), false)? {
                        intrinsics::BuiltinOutcome::Value(value) => return Ok(value),
                        intrinsics::BuiltinOutcome::Call {
                            callee: next,
                            this_value: next_this,
                            arguments: next_arguments,
                        } => {
                            self.hold_forwarded_call(next, next_this, &next_arguments);
                            callee = next;
                            this_value = next_this;
                            arguments = Cow::Owned(next_arguments);
                        }
                        intrinsics::BuiltinOutcome::GeneratorResume {
                            generator,
                            completion,
                        } => return self.resume_generator(generator, completion),
                        intrinsics::BuiltinOutcome::AsyncGeneratorResume {
                            generator,
                            completion,
                        } => return self.enqueue_async_generator_request(generator, completion),
                    }
                }
                CalleeKind::Runtime {
                    target,
                    captures,
                    context,
                } => {
                    if self.stack_overflows() {
                        return Err(EvalFailure::Throw(STACK_OVERFLOW));
                    }
                    let flags = self.module_code(target.module).functions()
                        [target.function.get() as usize]
                        .flags();
                    if flags.is_generator {
                        let start = GeneratorStart {
                            target,
                            context,
                            captures,
                            this_value,
                            new_target: Value::UNDEFINED,
                            args: arguments.as_ref().to_vec(),
                        };
                        return self.start_generator(start, flags);
                    }
                    if flags.is_async && !flags.is_generator {
                        return crate::vm::generator_async::start_async_function(
                            self,
                            target,
                            &captures,
                            context,
                            this_value,
                            Value::UNDEFINED,
                            arguments.as_ref(),
                        );
                    }
                    let stop_depth = self.frames.len();
                    let return_to = self.frames.last().map(|frame| ReturnTo {
                        destination: None,
                        call_pc: frame.pc,
                        constructed: None,
                    });
                    self.push_frame(ActivationRequest {
                        target,
                        captures: &captures,
                        context,
                        this_value,
                        new_target: Value::UNDEFINED,
                        arguments: arguments.as_ref(),
                        return_to,
                    })
                    .map_err(|error| EvalFailure::Runtime(error.kind))?;
                    self.callback_boundaries.push(stop_depth);
                    let result = self.run_loop(stop_depth);
                    self.callback_boundaries
                        .pop()
                        .expect("nested runtime callback owns its unwind boundary");
                    return match result {
                        Ok(None) => self.last_completion.take().ok_or(EvalFailure::Runtime(
                            RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            },
                        )),
                        Ok(Some(execution)) => Ok(execution.value),
                        Err(error) => {
                            self.unwind_frames_to(stop_depth);
                            match error.kind {
                                RuntimeErrorKind::UncaughtThrow { value, origin, .. } => {
                                    Err(EvalFailure::ThrowValueOrigin { value, origin })
                                }
                                kind => Err(EvalFailure::Runtime(kind)),
                            }
                        }
                    };
                }
                CalleeKind::Bound => {
                    let bound = self
                        .flatten_bound(callee, this_value, arguments.as_ref(), Value::UNDEFINED)
                        .map_err(EvalFailure::Runtime)?;
                    callee = bound.target;
                    this_value = bound.this_value;
                    arguments = Cow::Owned(bound.arguments);
                }
                CalleeKind::Proxy => {
                    return self.with_proxy_dispatch(|machine| {
                        crate::builtins::proxy::call(
                            machine,
                            callee,
                            this_value,
                            arguments.as_ref(),
                        )
                    });
                }
                CalleeKind::ProxyRevoker => {
                    return crate::builtins::proxy::call_revoker(self, callee);
                }
                CalleeKind::NotCallable => {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "call",
                    }));
                }
            }
        }
    }

    pub(super) fn unwind_frames_to(&mut self, depth: usize) {
        while self.frames.len() > depth {
            let frame = self.frames.pop().expect("frame depth was checked");
            self.context_global = frame.outer_context;
            self.live_registers -= frame.registers.len();
        }
    }

    pub(super) fn complete_frame(&mut self, returned: Value) -> Option<Execution> {
        let frame = self.frames.pop().expect("an activation is executing");
        self.context_global = frame.outer_context;
        self.live_registers -= frame.registers.len();
        match frame.return_to {
            None => {
                let outcome = ExecutionOutcome {
                    stdout: Vec::new(),
                    exit_code: 0,
                };
                Some(Execution {
                    outcome,
                    value: returned,
                    link: returned,
                    entry_registers: frame.registers,
                })
            }
            Some(return_to) => {
                let value = match return_to.constructed {
                    Some(object) if !self.is_object(returned) => object,
                    _ => returned,
                };
                if let Some(destination) = return_to.destination {
                    self.frames.last_mut().expect("callee has caller").registers[destination] =
                        value;
                } else {
                    self.last_completion = Some(value);
                }
                None
            }
        }
    }

    pub(super) fn resolve_failure(
        &mut self,
        failure: EvalFailure,
        pc: usize,
    ) -> Result<(), RuntimeError> {
        match failure {
            EvalFailure::Throw(origin) => self.throw(Value::UNDEFINED, origin, pc),
            EvalFailure::ThrowValue(value) => self.throw(value, ThrowOrigin::Bytecode, pc),
            EvalFailure::ThrowValueOrigin { value, origin } => self.throw(value, origin, pc),
            EvalFailure::Runtime(kind) => Err(self.error_here_at(kind, pc)),
        }
    }

    pub(super) fn throw_type(
        &mut self,
        operation: &'static str,
        pc: usize,
    ) -> Result<(), RuntimeError> {
        self.throw(Value::UNDEFINED, ThrowOrigin::TypeError { operation }, pc)
    }

    pub(super) fn throw(
        &mut self,
        value: Value,
        origin: ThrowOrigin,
        faulting_pc: usize,
    ) -> Result<(), RuntimeError> {
        let site_module = self
            .frames
            .last()
            .expect("an activation is executing")
            .module;
        let site_function = self
            .frames
            .last()
            .expect("an activation is executing")
            .function;
        let mut search_pc = faulting_pc;
        loop {
            if self
                .callback_boundaries
                .last()
                .is_some_and(|boundary| self.frames.len() == *boundary)
            {
                return Err(self.error_at_in_module(
                    RuntimeErrorKind::UncaughtThrow {
                        value,
                        origin,
                        constructor_name: None,
                        message: None,
                    },
                    site_module,
                    site_function,
                    faulting_pc,
                ));
            }
            let frame_index = self.frames.len() - 1;
            let function_index = self.frames[frame_index].function;
            let module = self.frames[frame_index].module;
            let function = &self.module_code(module).functions()[function_index];
            if let Some(handler) = innermost_handler(function, search_pc) {
                // Bytecode throws and already-materialized engine errors keep
                // their supplied value. Only an unmaterialized (UNDEFINED)
                // non-Bytecode origin allocates an intrinsic error object.
                let catch_value = if catch_value_needs_materialization(value, origin) {
                    self.materialize_engine_origin(origin).map_err(|kind| {
                        self.error_at_in_module(kind, site_module, site_function, faulting_pc)
                    })?
                } else {
                    value
                };
                let frame = &mut self.frames[frame_index];
                frame.registers[handler.catch_register.get() as usize] = catch_value;
                frame.pc = handler.handler.get() as usize;
                return Ok(());
            }
            let frame = self.frames.pop().expect("throw walks live frames");
            self.context_global = frame.outer_context;
            self.live_registers -= frame.registers.len();
            match frame.return_to {
                Some(return_to) => search_pc = return_to.call_pc,
                None => {
                    return Err(self.error_at_in_module(
                        RuntimeErrorKind::UncaughtThrow {
                            value,
                            origin,
                            constructor_name: None,
                            message: None,
                        },
                        site_module,
                        site_function,
                        faulting_pc,
                    ));
                }
            }
        }
    }

    pub(super) fn error_here(&self, kind: RuntimeErrorKind) -> RuntimeError {
        let frame = self.frames.last().expect("an activation is executing");
        self.error_at(kind, frame.function, frame.pc)
    }

    pub(super) fn error_here_at(&self, kind: RuntimeErrorKind, pc: usize) -> RuntimeError {
        let function = self
            .frames
            .last()
            .expect("an activation is executing")
            .function;
        self.error_at(kind, function, pc)
    }

    pub(super) fn error_at(
        &self,
        kind: RuntimeErrorKind,
        function: usize,
        pc: usize,
    ) -> RuntimeError {
        self.error_at_in_module(kind, self.active_module_id(), function, pc)
    }

    pub(crate) fn error_at_in_module(
        &self,
        kind: RuntimeErrorKind,
        module: ModuleId,
        function: usize,
        pc: usize,
    ) -> RuntimeError {
        let code = self.module_code(module);
        let metadata = &code.functions()[function];
        let function_name =
            metadata
                .name()
                .and_then(|id| match &code.constants()[id.get() as usize] {
                    Constant::String(name) => Some(name.clone()),
                    _ => None,
                });
        RuntimeError {
            kind,
            function: FunctionId::new(function as u32),
            pc: Pc::new(pc as u32),
            source: RuntimeSource {
                function_name,
                instruction: metadata.code()[pc],
            },
        }
    }

    // ---- property keys -----------------------------------------------------

    /// Normalizes a register value into a property key. A runtime string borrows
    /// its text; a private name yields its slot identity; everything else is
    /// coerced with `ToString`.
    pub(super) fn property_key_from_value(
        &mut self,
        value: Value,
    ) -> Result<PropertyKey, EvalFailure> {
        if let Some(index) = self.string_slot(value) {
            let text = self.flat_string(index);
            return Ok(PropertyKey::Named(self.atoms.intern(text)));
        }
        match self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
            Some(index) => match &self.heap[index] {
                HeapEntry::Symbol { .. } => Ok(PropertyKey::Symbol(index as u32)),
                HeapEntry::PrivateName { .. } => Ok(PropertyKey::Private(index as u32)),
                _ => {
                    let text = self.value_to_string(value, 0)?;
                    Ok(PropertyKey::Named(self.atoms.intern(text)))
                }
            },
            None => {
                let text = self.value_to_string(value, 0)?;
                Ok(PropertyKey::Named(self.atoms.intern(text)))
            }
        }
    }

    // ---- property get ------------------------------------------------------

    pub(super) fn resolve_get(
        &mut self,
        object: Value,
        key: &PropertyKey,
        receiver: Value,
    ) -> Result<GetOutcome, EvalFailure> {
        let slot = self.runtime_slot(object).map_err(EvalFailure::Runtime)?;
        let start = match slot {
            Some(index) => {
                if matches!(self.heap[index], HeapEntry::ProcessEnv { .. }) {
                    let PropertyKey::Named(name) = key else {
                        return Ok(GetOutcome::Value(Value::UNDEFINED));
                    };
                    let key_str = self.atoms.utf8(*name).map(|text| text.to_owned());
                    let text = key_str
                        .as_deref()
                        .and_then(|name| self.host.env(name))
                        .map(EcmaString::encode);
                    return match text {
                        Some(text) => self
                            .allocate(HeapEntry::String(text))
                            .map(GetOutcome::Value)
                            .map_err(EvalFailure::Runtime),
                        None => Ok(GetOutcome::Value(Value::UNDEFINED)),
                    };
                }
                if let Some(found) = self.primitive_get(index, key) {
                    return self.found_outcome(found);
                }
                match self.heap[index] {
                    HeapEntry::String(_) | HeapEntry::Rope { .. } => self
                        .runtime_slot(self.intrinsics.string_prototype)
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::BigInt(_) => self
                        .runtime_slot(self.intrinsics.builtins.bigint_prototype())
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::PrivateName { .. } => self
                        .runtime_slot(self.intrinsics.object_prototype)
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::Symbol { .. } => self
                        .runtime_slot(self.intrinsics.builtins.symbol_prototype())
                        .map_err(EvalFailure::Runtime)?,
                    _ => Some(index),
                }
            }
            None => {
                let prototype = match object.decode() {
                    Some(Decoded::Boolean(_)) => self.intrinsics.boolean_prototype,
                    Some(Decoded::Number(_) | Decoded::Int32(_)) => {
                        self.intrinsics.number_prototype
                    }
                    _ => return Ok(GetOutcome::Value(Value::UNDEFINED)),
                };
                self.runtime_slot(prototype).map_err(EvalFailure::Runtime)?
            }
        };
        let Some(mut node) = start else {
            return Ok(GetOutcome::Value(Value::UNDEFINED));
        };
        for _ in 0..=self.heap.len() {
            if !matches!(key, PropertyKey::Private(_))
                && matches!(self.heap[node], HeapEntry::Proxy { .. })
            {
                let value =
                    self.internal_get(self.value_for_runtime_index(node)?, key, receiver)?;
                return Ok(GetOutcome::Value(value));
            }
            if let PropertyKey::Named(name) = key
                && let HeapEntry::TypedArray { .. } = &self.heap[node]
                && let Some(typed_index) = typedarray::typed_array_index(self.atoms.resolve(*name))
            {
                let view = self.value_for_runtime_index(node)?;
                let value = match typed_index {
                    Some(offset) => typedarray::read_element(self, view, offset)?,
                    None => Value::UNDEFINED,
                };
                return Ok(GetOutcome::Value(value));
            }
            if let Some(found) = self.own_get(node, key) {
                return self.found_outcome(found);
            }
            match self.prototype_index(node)? {
                Some(next) => node = next,
                None => return Ok(GetOutcome::Value(Value::UNDEFINED)),
            }
        }
        Ok(GetOutcome::Value(Value::UNDEFINED))
    }

    pub(super) fn resolve_get_atom(
        &mut self,
        object: Value,
        atom: Atom,
        receiver: Value,
    ) -> Result<GetOutcome, EvalFailure> {
        debug_assert!(self.atoms.is_ascii(atom));
        let slot = self.runtime_slot(object).map_err(EvalFailure::Runtime)?;
        let start = match slot {
            Some(index) => {
                if matches!(self.heap[index], HeapEntry::ProcessEnv { .. }) {
                    return match self
                        .atoms
                        .utf8(atom)
                        .and_then(|name| self.host.env(name))
                        .map(EcmaString::encode)
                    {
                        Some(text) => self
                            .allocate(HeapEntry::String(text))
                            .map(GetOutcome::Value)
                            .map_err(EvalFailure::Runtime),
                        None => Ok(GetOutcome::Value(Value::UNDEFINED)),
                    };
                }
                let is_string = matches!(
                    &self.heap[index],
                    HeapEntry::String(_) | HeapEntry::Rope { .. }
                );
                if is_string && self.atoms.eq_ascii(atom, "length") {
                    let len = self.string_len(index);
                    return Ok(GetOutcome::Value(number_value(len as f64)));
                }
                if is_string && let Some(offset) = self.atoms.array_index(atom) {
                    let text = self.flat_string(index);
                    if let Some(unit) = text.unit_at(offset as usize) {
                        return Ok(GetOutcome::Text(EcmaString::from_units(&[unit])));
                    }
                }
                match self.heap[index] {
                    HeapEntry::String(_) | HeapEntry::Rope { .. } => self
                        .runtime_slot(self.intrinsics.string_prototype)
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::BigInt(_) => self
                        .runtime_slot(self.intrinsics.builtins.bigint_prototype())
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::PrivateName { .. } => self
                        .runtime_slot(self.intrinsics.object_prototype)
                        .map_err(EvalFailure::Runtime)?,
                    HeapEntry::Symbol { .. } => self
                        .runtime_slot(self.intrinsics.builtins.symbol_prototype())
                        .map_err(EvalFailure::Runtime)?,
                    _ => Some(index),
                }
            }
            None => {
                let prototype = match object.decode() {
                    Some(Decoded::Boolean(_)) => self.intrinsics.boolean_prototype,
                    Some(Decoded::Number(_) | Decoded::Int32(_)) => {
                        self.intrinsics.number_prototype
                    }
                    _ => return Ok(GetOutcome::Value(Value::UNDEFINED)),
                };
                self.runtime_slot(prototype).map_err(EvalFailure::Runtime)?
            }
        };
        let ascii_key = PropertyKey::Named(atom);
        let Some(mut node) = start else {
            return Ok(GetOutcome::Value(Value::UNDEFINED));
        };
        for _ in 0..=self.heap.len() {
            if matches!(self.heap[node], HeapEntry::Proxy { .. }) {
                let base = self.value_for_runtime_index(node)?;
                let value = self.internal_get(base, &ascii_key, receiver)?;
                return Ok(GetOutcome::Value(value));
            }
            if let HeapEntry::TypedArray { .. } = &self.heap[node]
                && let Some(typed_index) = typedarray::typed_array_index(self.atoms.resolve(atom))
            {
                let view = self.value_for_runtime_index(node)?;
                let value = match typed_index {
                    Some(offset) => typedarray::read_element(self, view, offset)?,
                    None => Value::UNDEFINED,
                };
                return Ok(GetOutcome::Value(value));
            }
            if let Some(found) = self.own_get_atom(node, atom) {
                return self.found_outcome(found);
            }
            match self.prototype_index(node)? {
                Some(next) => node = next,
                None => return Ok(GetOutcome::Value(Value::UNDEFINED)),
            }
        }
        Ok(GetOutcome::Value(Value::UNDEFINED))
    }
    pub(super) fn found_outcome(&mut self, found: Found) -> Result<GetOutcome, EvalFailure> {
        match found {
            Found::Value(Value::UNINITIALIZED) => Err(self.uninitialized_read()),
            Found::Value(value) => Ok(GetOutcome::Value(value)),
            Found::Text(text) => Ok(GetOutcome::Text(text)),
            Found::Getter(getter) => Ok(GetOutcome::Getter(getter)),
            Found::Failure(kind) => Err(self.read_failure(kind)),
            Found::NoGetter => Ok(GetOutcome::Value(Value::UNDEFINED)),
        }
    }

    /// The `ReferenceError` of a read before a binding is initialized.
    pub(super) fn uninitialized_read(&mut self) -> EvalFailure {
        let id = self
            .intrinsics
            .builtins
            .id_named("ReferenceError")
            .expect("ReferenceError intrinsic is installed");
        match self.throw_error(
            id,
            EcmaString::encode("Cannot access lexical binding before initialization"),
        ) {
            EvalFailure::ThrowValue(value) => EvalFailure::ThrowValueOrigin {
                value,
                origin: ThrowOrigin::ReferenceError {
                    operation: "lexical binding is uninitialized",
                },
            },
            failure => failure,
        }
    }

    /// The failure of a read. A program can catch a read before initialization, and
    /// any other kind ends it.
    pub(crate) fn read_failure(&mut self, kind: RuntimeErrorKind) -> EvalFailure {
        match kind {
            RuntimeErrorKind::TemporalDeadZone { .. } => self.uninitialized_read(),
            kind => EvalFailure::Runtime(kind),
        }
    }

    /// Bounds-resolved element count of the TypedArray at `index`. Detached
    /// or out-of-bounds views expose zero accessible elements.
    pub(super) fn typed_array_length_at(&self, index: usize) -> Option<usize> {
        let view = self.value_for_runtime_index(index).ok()?;
        let bounds = typedarray::typed_array_bounds(self, view).ok()?;
        (!bounds.out_of_bounds).then_some(bounds.element_length)
    }

    pub(super) fn primitive_get(&mut self, index: usize, key: &PropertyKey) -> Option<Found> {
        if !matches!(
            &self.heap[index],
            HeapEntry::String(_) | HeapEntry::Rope { .. }
        ) {
            return None;
        }
        if let PropertyKey::Named(atom) = key
            && self.atoms.eq_ascii(*atom, "length")
        {
            return Some(Found::Value(number_value(self.string_len(index) as f64)));
        }
        let text = self.flat_string(index);
        string_own_get(&text, &self.atoms, key)
    }

    pub(super) fn own_get_atom(&mut self, index: usize, atom: Atom) -> Option<Found> {
        debug_assert!(self.atoms.is_ascii(atom));
        let boxed_text = match &self.heap[index] {
            HeapEntry::Object {
                boxed_primitive: Some(primitive),
                ..
            } => self.string_slot(*primitive),
            _ => None,
        };
        let boxed_text = boxed_text.map(|slot| self.flat_string(slot));
        match &self.heap[index] {
            HeapEntry::Object {
                properties,
                boxed_primitive,
                ..
            } => {
                if let Some(found) =
                    property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
                {
                    return Some(found);
                }
                if boxed_primitive.is_some() {
                    return boxed_text.as_ref().and_then(|text| {
                        string_own_get(text, &self.atoms, &PropertyKey::Named(atom))
                    });
                }
                None
            }
            HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Script { properties, .. }
            | HeapEntry::NativeFunction { properties, .. }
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
            | HeapEntry::ProxyRevoker { properties, .. }
            | HeapEntry::ArrayBuffer { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. } => {
                property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
            }
            HeapEntry::DataView { properties, .. } => {
                property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
            }
            HeapEntry::Array {
                elements,
                properties,
                ..
            } => {
                if self.atoms.eq_ascii(atom, "length") {
                    return Some(Found::Value(number_value(elements.len() as f64)));
                }
                if let Some(offset) = self.atoms.array_index(atom)
                    && let Some(element) = elements.get(offset as usize)
                    && *element != Value::HOLE
                {
                    return Some(Found::Value(*element));
                }
                property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
            }
            HeapEntry::TypedArray { properties, .. } => {
                if let Some(typed_index) = typedarray::typed_array_index(self.atoms.resolve(atom)) {
                    return typed_index
                        .zip(self.typed_array_length_at(index))
                        .is_some_and(|(offset, length)| offset < length)
                        .then_some(Found::Value(Value::UNDEFINED));
                }
                property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
            }
            HeapEntry::Function {
                module,
                function,
                properties,
                ..
            } => {
                if let Some(found) =
                    property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
                {
                    return Some(found);
                }
                if properties.contains_key(
                    &self.shapes,
                    &self.intrinsics.builtins.function_reified_key(),
                ) {
                    return None;
                }
                let metadata = &self.module_code(*module).functions()[function.get() as usize];
                if self.atoms.eq_ascii(atom, "length") {
                    return Some(Found::Value(
                        number_value(metadata.parameter_count() as f64),
                    ));
                }
                if self.atoms.eq_ascii(atom, "name") {
                    return Some(Found::Text(
                        metadata
                            .name()
                            .map(|id| self.constant_text(*module, id).clone())
                            .unwrap_or_default(),
                    ));
                }
                None
            }
            HeapEntry::ModuleNamespace { module } => {
                let key = self
                    .program_module(*module)
                    .exports
                    .iter()
                    .map(|export| self.constant_text(*module, export.name))
                    .find(|candidate| {
                        self.atoms
                            .utf8(atom)
                            .is_some_and(|name| candidate.eq_ascii(name))
                    })?
                    .clone();
                match self.namespace_export(*module, &key) {
                    Ok(Some(value)) => Some(Found::Value(value)),
                    Ok(None) => None,
                    Err(kind) => Some(Found::Failure(kind)),
                }
            }
            HeapEntry::ExternalModuleNamespace { specifier } => {
                let export = self.registry.external[specifier].exports.iter().find_map(
                    |(candidate, export)| {
                        self.atoms
                            .utf8(atom)
                            .is_some_and(|name| candidate.eq_ascii(name))
                            .then_some(export)
                    },
                )?;
                Some(Found::Value(export.cell.map_or(export.value, |cell| {
                    self.registry.cells[cell.0].value
                })))
            }
            HeapEntry::RegExp { properties, .. } => {
                property_lookup(properties, &self.shapes, &PropertyKey::Named(atom))
            }
            HeapEntry::HashState { update, digest, .. } if self.atoms.eq_ascii(atom, "update") => {
                Some(Found::Value(*update))
            }
            HeapEntry::HashState { digest, .. } if self.atoms.eq_ascii(atom, "digest") => {
                Some(Found::Value(*digest))
            }
            HeapEntry::HashState { .. } => None,
            HeapEntry::ProcessEnv { .. } => self
                .atoms
                .utf8(atom)
                .and_then(|name| self.host.env(name))
                .map(|value| Found::Text(EcmaString::encode(value))),
            HeapEntry::String(_)
            | HeapEntry::Rope { .. }
            | HeapEntry::BigInt(_)
            | HeapEntry::Symbol { .. }
            | HeapEntry::PrivateName { .. }
            | HeapEntry::Iterator { .. }
            | HeapEntry::PromiseResolver { .. }
            | HeapEntry::PromiseAll { .. }
            | HeapEntry::AsyncActivation { .. }
            | HeapEntry::Proxy { .. }
            | HeapEntry::PromiseAllElement { .. } => None,
            HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
        }
    }

    /// Looks up an own property of the heap entry at `index`, returning `None`
    /// when the key is absent so the caller may continue up the prototype chain.
    pub(super) fn own_get(&mut self, index: usize, key: &PropertyKey) -> Option<Found> {
        let is_string = matches!(
            &self.heap[index],
            HeapEntry::String(_) | HeapEntry::Rope { .. }
        );
        if is_string
            && let PropertyKey::Named(atom) = key
            && self.atoms.eq_ascii(*atom, "length")
        {
            return Some(Found::Value(number_value(self.string_len(index) as f64)));
        }
        let boxed = match &self.heap[index] {
            HeapEntry::Object {
                properties,
                boxed_primitive: Some(primitive),
                ..
            } => {
                if let Some(found) = property_lookup(properties, &self.shapes, key) {
                    return Some(found);
                }
                Some(*primitive)
            }
            _ => None,
        };
        if let Some(primitive) = boxed
            && let Some(slot) = self.string_slot(primitive)
        {
            if let PropertyKey::Named(atom) = key
                && self.atoms.eq_ascii(*atom, "length")
            {
                return Some(Found::Value(number_value(self.string_len(slot) as f64)));
            }
            let text = self.flat_string(slot);
            return string_own_get(&text, &self.atoms, key);
        }
        let direct_text =
            (is_string && matches!(key, PropertyKey::Named(_))).then(|| self.flat_string(index));
        match &self.heap[index] {
            HeapEntry::Object { properties, .. } => {
                if let Some(found) = property_lookup(properties, &self.shapes, key) {
                    return Some(found);
                }
                None
            }
            HeapEntry::Generator { properties, .. }
            | HeapEntry::AsyncGenerator { properties, .. }
            | HeapEntry::AsyncFromSync { properties, .. }
            | HeapEntry::Script { properties, .. }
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
            | HeapEntry::ProxyRevoker { properties, .. }
            | HeapEntry::SharedArrayBuffer { properties, .. } => {
                property_lookup(properties, &self.shapes, key)
            }
            HeapEntry::DataView { properties, .. } => {
                property_lookup(properties, &self.shapes, key)
            }
            HeapEntry::Array {
                elements,
                properties,
                ..
            } => {
                if let PropertyKey::Named(atom) = key {
                    if self.atoms.eq_ascii(*atom, "length") {
                        return Some(Found::Value(number_value(elements.len() as f64)));
                    }
                    if let Some(offset) = self.atoms.array_index(*atom)
                        && let Some(element) = elements.get(offset as usize)
                        && *element != Value::HOLE
                    {
                        return Some(Found::Value(*element));
                    }
                }
                property_lookup(properties, &self.shapes, key)
            }
            HeapEntry::TypedArray { properties, .. } => {
                if let PropertyKey::Named(atom) = key
                    && let Some(typed_index) =
                        typedarray::typed_array_index(self.atoms.resolve(*atom))
                {
                    return typed_index
                        .zip(self.typed_array_length_at(index))
                        .is_some_and(|(offset, length)| offset < length)
                        .then_some(Found::Value(Value::UNDEFINED));
                }
                property_lookup(properties, &self.shapes, key)
            }
            HeapEntry::Function {
                module,
                function,
                properties,
                ..
            } => {
                if let Some(found) = property_lookup(properties, &self.shapes, key) {
                    return Some(found);
                }
                if let PropertyKey::Named(atom) = key
                    && !properties.contains_key(
                        &self.shapes,
                        &self.intrinsics.builtins.function_reified_key(),
                    )
                {
                    let metadata = &self.module_code(*module).functions()[function.get() as usize];
                    if self.atoms.eq_ascii(*atom, "length") {
                        return Some(Found::Value(
                            number_value(metadata.parameter_count() as f64),
                        ));
                    }
                    if self.atoms.eq_ascii(*atom, "name") {
                        return Some(Found::Text(
                            metadata
                                .name()
                                .map(|id| self.constant_text(*module, id).clone())
                                .unwrap_or_default(),
                        ));
                    }
                }
                None
            }
            HeapEntry::ModuleNamespace { module } => {
                let PropertyKey::Named(atom) = key else {
                    return None;
                };
                match self.namespace_export(*module, self.atoms.resolve(*atom)) {
                    Ok(Some(value)) => Some(Found::Value(value)),
                    Ok(None) => None,
                    Err(kind) => Some(Found::Failure(kind)),
                }
            }
            HeapEntry::ExternalModuleNamespace { specifier } => {
                let PropertyKey::Named(atom) = key else {
                    return None;
                };
                let export = self.registry.external[specifier]
                    .exports
                    .get(self.atoms.resolve(*atom))?;
                Some(Found::Value(export.cell.map_or(export.value, |cell| {
                    self.registry.cells[cell.0].value
                })))
            }
            HeapEntry::NativeFunction { properties, .. } => {
                property_lookup(properties, &self.shapes, key)
            }
            HeapEntry::RegExp { properties, .. } => property_lookup(properties, &self.shapes, key),
            HeapEntry::HashState { update, digest, .. } => {
                let PropertyKey::Named(atom) = key else {
                    return None;
                };
                if self.atoms.eq_ascii(*atom, "update") {
                    Some(Found::Value(*update))
                } else if self.atoms.eq_ascii(*atom, "digest") {
                    Some(Found::Value(*digest))
                } else {
                    None
                }
            }
            HeapEntry::String(_) | HeapEntry::Rope { .. } => direct_text
                .as_ref()
                .and_then(|text| string_own_get(text, &self.atoms, key)),
            HeapEntry::ProcessEnv { .. } => match key {
                PropertyKey::Named(atom) => self
                    .atoms
                    .utf8(*atom)
                    .and_then(|name| self.host.env(name))
                    .map(|value| Found::Text(EcmaString::encode(value))),
                _ => None,
            },
            HeapEntry::BigInt(_)
            | HeapEntry::Symbol { .. }
            | HeapEntry::PrivateName { .. }
            | HeapEntry::Iterator { .. }
            | HeapEntry::PromiseResolver { .. }
            | HeapEntry::PromiseAll { .. }
            | HeapEntry::AsyncActivation { .. }
            | HeapEntry::Proxy { .. }
            | HeapEntry::PromiseAllElement { .. } => None,
            HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
        }
    }

    pub(super) fn namespace_export(
        &self,
        module: ModuleId,
        name: &EcmaString,
    ) -> Result<Option<Value>, RuntimeErrorKind> {
        if module.get() as usize >= self.dynamic_base {
            return Ok(None);
        }
        match self.program().resolve_export(module, name) {
            Some(ResolvedExport::Local { module, binding }) => {
                let cell = self.registry.modules[module.get() as usize].binding_cells
                    [binding.get() as usize]
                    .expect("verified export resolves to a linked cell");
                let value = self.registry.cells[cell.0].value;
                if value.is_uninitialized() {
                    Err(RuntimeErrorKind::TemporalDeadZone { module, binding })
                } else {
                    Ok(Some(value))
                }
            }
            Some(ResolvedExport::External { module, edge, name }) => {
                let Some(specifier) = self.external_specifier(module, edge) else {
                    return Err(RuntimeErrorKind::ExternalModuleUnavailable { module, edge });
                };
                let name = self.constant_text(module, name);
                let Some(export) = self.registry.external[&specifier].exports.get(name) else {
                    return Err(RuntimeErrorKind::ExternalModuleUnavailable { module, edge });
                };
                let Some(cell) = export.cell else {
                    return Err(RuntimeErrorKind::ExternalModuleUnavailable { module, edge });
                };
                Ok(Some(self.registry.cells[cell.0].value))
            }
            None => Ok(None),
        }
    }
}
