use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn attach_dynamic_import_reactions(
        &mut self,
        evaluation: Value,
        promise: Value,
        target: ModuleId,
    ) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(evaluation)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "dynamic import evaluation promise",
            }))?;
        let state = match &self.heap[index] {
            HeapEntry::Promise { state, .. } => state.clone(),
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "dynamic import evaluation promise",
                }));
            }
        };
        let context = self.context_global;
        match state {
            PromiseState::Pending { .. } => {
                self.charge_promise_reactions(index, 2)?;
                let HeapEntry::Promise {
                    state:
                        PromiseState::Pending {
                            fulfill_reactions,
                            reject_reactions,
                        },
                    ..
                } = &mut self.heap[index]
                else {
                    unreachable!("promise state was cloned from pending");
                };
                fulfill_reactions.push(PromiseReaction::DynamicImportFulfill {
                    promise,
                    target,
                    context,
                });
                reject_reactions.push(PromiseReaction::DynamicImportReject { promise, context });
                Ok(())
            }
            PromiseState::Fulfilled { .. } => {
                let namespace = self
                    .module_namespace(target, target)
                    .map_err(|error| EvalFailure::Runtime(error.kind))?;
                self.resolve_promise(promise, namespace)
                    .map_err(EvalFailure::Runtime)
            }
            PromiseState::Rejected { reason, origin } => self
                .reject_promise(promise, reason, origin)
                .map_err(EvalFailure::Runtime),
        }
    }

    /// Evaluates `import(specifier)` in the runtime plane. It always returns a
    /// promise for ordinary resolution and coercion failures rather than
    /// throwing those failures synchronously.
    pub(super) fn import_dynamic_expression(
        &mut self,
        requester: ModuleId,
        specifier: Value,
    ) -> Result<Value, EvalFailure> {
        let specifier = match self.coerce_string_observable(specifier) {
            Ok(specifier) => specifier,
            Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
            Err(failure) => {
                let promise = self.create_promise()?;
                self.reject_promise_failure(promise, failure)?;
                return Ok(promise);
            }
        };
        self.import_dynamic_resolved(requester, specifier)
    }

    pub(crate) fn import_dynamic_expression_with_attributes(
        &mut self,
        requester: ModuleId,
        specifier: Value,
        options: Value,
    ) -> Result<Value, EvalFailure> {
        let specifier = match self.coerce_string_observable(specifier) {
            Ok(specifier) => specifier,
            Err(EvalFailure::Runtime(kind)) => return Err(EvalFailure::Runtime(kind)),
            Err(failure) => {
                let promise = self.create_promise()?;
                self.reject_promise_failure(promise, failure)?;
                return Ok(promise);
            }
        };
        let attributes = match self.dynamic_import_attributes(options) {
            Ok(attributes) => attributes,
            Err(failure) => {
                let promise = self.create_promise()?;
                self.reject_promise_failure(promise, failure)?;
                return Ok(promise);
            }
        };
        if let Err(failure) = self.canonical_import_attributes(attributes) {
            let promise = self.create_promise()?;
            self.reject_promise_failure(promise, failure)?;
            return Ok(promise);
        }
        self.import_dynamic_resolved(requester, specifier)
    }

    pub(super) fn import_dynamic_resolved(
        &mut self,
        requester: ModuleId,
        specifier: EcmaString,
    ) -> Result<Value, EvalFailure> {
        let Some(target) = self.resolve_dynamic_specifier(requester, &specifier) else {
            let promise = self.create_promise()?;
            self.reject_promise_failure(
                promise,
                EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "resolve dynamic module specifier",
                }),
            )?;
            return Ok(promise);
        };
        match target {
            DynamicImportTarget::External(specifier) => {
                let namespace = self.registry.external[&specifier].namespace;
                let promise = self.create_promise()?;
                self.resolve_promise(promise, namespace)
                    .map_err(EvalFailure::Runtime)?;
                Ok(promise)
            }
            DynamicImportTarget::Local(target) => match self.import_dynamic(requester, target)? {
                DynamicImport::Ready(namespace) => {
                    let promise = self.create_promise()?;
                    self.resolve_promise(promise, namespace)
                        .map_err(EvalFailure::Runtime)?;
                    Ok(promise)
                }
                DynamicImport::Pending(evaluation) => {
                    let promise = self.create_promise()?;
                    self.attach_dynamic_import_reactions(evaluation, promise, target)?;
                    Ok(promise)
                }
                DynamicImport::Failed(error) => {
                    let promise = self.create_promise()?;
                    self.reject_promise_failure(promise, import_failure(&error))?;
                    Ok(promise)
                }
            },
        }
    }

    pub(super) fn dynamic_import_attributes(
        &mut self,
        options: Value,
    ) -> Result<Option<Value>, EvalFailure> {
        if options == Value::UNDEFINED {
            return Ok(None);
        }
        if !self.is_object(options) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "import options is not an object",
            }));
        }
        let with_key = PropertyKey::Named(self.intern_str("with"));
        let attributes = self.get_property_key(options, &with_key)?;
        if attributes != Value::UNDEFINED {
            return self.require_attributes_object(attributes);
        }
        let assert_key = PropertyKey::Named(self.intern_str("assert"));
        let attributes = self.get_property_key(options, &assert_key)?;
        self.require_attributes_object(attributes)
    }

    pub(super) fn require_attributes_object(
        &self,
        attributes: Value,
    ) -> Result<Option<Value>, EvalFailure> {
        if attributes == Value::UNDEFINED {
            return Ok(None);
        }
        if !self.is_object(attributes) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "import attributes is not an object",
            }));
        }
        Ok(Some(attributes))
    }

    pub(crate) fn canonical_import_attributes(
        &mut self,
        attributes: Option<Value>,
    ) -> Result<(), EvalFailure> {
        let Some(attributes) = attributes else {
            return Ok(());
        };
        for key in self.internal_own_property_keys(attributes)? {
            if !self.own_property_is_enumerable(attributes, &key)? {
                continue;
            }
            let value = self.get_property_key(attributes, &key)?;
            if self.string_value(value).is_none() {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "import attribute value is not a string",
                }));
            }
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "import attributes are not supported by this host",
            }));
        }
        Ok(())
    }

    pub(crate) fn import_namespace_with_attributes(
        &mut self,
        requester: ModuleId,
        specifier: ConstantId,
        attributes: Value,
    ) -> Result<Value, EvalFailure> {
        self.canonical_import_attributes(Some(attributes))?;
        self.import_namespace(requester, specifier)
    }

    /// Reports whether the resolved dynamic edge also carries a static
    /// component; coalesced edges follow static namespace semantics.
    pub(super) fn import_edge_has_static(&self, module: ModuleId, specifier: ConstantId) -> bool {
        let name = self.constant_text(module, specifier);
        self.program_module(module).edges.iter().any(|edge| {
            edge.kind.has_dynamic()
                && edge.kind.has_static()
                && self.constant_text(module, edge.specifier) == name
        })
    }

    /// Evaluates one module's static dependency graph and starts its entry.
    /// The DFS never drains the event loop: a dependency already in flight
    /// contributes one attached reaction per parent, and the module parks in
    /// [`ModuleState::EvaluatingAsync`] until the last dependency fulfills.
    /// Entry failures settle the module and propagate as `Err` exactly as
    /// before; [`ModuleStart::Pending`] replaces the old blocking wait.
    pub(super) fn evaluate_module(
        &mut self,
        module: ModuleId,
    ) -> Result<ModuleStart, RuntimeError> {
        if let ModuleState::EvaluatingAsync {
            record, promise, ..
        } = &self.registry.modules[module.get() as usize].state
        {
            return Ok(ModuleStart::Pending(ModulePending {
                record: *record,
                promise: *promise,
            }));
        }
        let dependencies = match self.begin_module_evaluation(module)? {
            ModuleEvaluation::Cycle => return Ok(ModuleStart::Cached),
            ModuleEvaluation::Evaluated(result) => return result.map(|()| ModuleStart::Cached),
            ModuleEvaluation::Ready(dependencies) => dependencies,
        };
        let (pending_deps, pending_pair) = self.with_native_roots(&[], |machine| {
            machine.evaluate_dependencies(module, dependencies)
        })?;
        if pending_deps > 0 {
            let pair = pending_pair.expect("pending dependencies forced the shared pair");
            self.registry.modules[module.get() as usize].state = ModuleState::EvaluatingAsync {
                record: pair.record,
                promise: pair.promise,
                pending_deps,
            };
            return Ok(ModuleStart::Pending(pair));
        }
        let start = self.start_ready_entry(module, None);
        if let ModuleStart::Settled(result) = &start {
            // The async terminal turn already settled module state through
            // `settle_async_step`; `finish_module_evaluation` remains the
            // single state writer for synchronous entries.
            self.finish_module_evaluation(module, result.clone())?;
        }
        Ok(start)
    }

    /// Evaluates each static dependency of `module`, counting the pending
    /// ones. The shared pair is not in the module state until the count is
    /// known, so it stays in the innermost native root frame meanwhile.
    pub(super) fn evaluate_dependencies(
        &mut self,
        module: ModuleId,
        dependencies: Vec<ModuleId>,
    ) -> Result<(usize, Option<ModulePending>), RuntimeError> {
        let mut pending_deps = 0usize;
        let mut pending_pair: Option<ModulePending> = None;
        for dependency in dependencies {
            match self.evaluate_module(dependency) {
                Ok(ModuleStart::Settled(_)) | Ok(ModuleStart::Cached) => {}
                Ok(ModuleStart::Pending(pair)) => {
                    if pending_pair.is_none() {
                        let shared = match self.create_module_async_pair(module) {
                            Ok(pair) => pair,
                            Err(failure) => {
                                return Err(self.module_alloc_failure(module, failure));
                            }
                        };
                        self.native_roots
                            .last_mut()
                            .expect("the caller pushed a native root frame")
                            .extend([shared.record, shared.promise]);
                        pending_pair = Some(shared);
                    }
                    if let Err(failure) = self.attach_module_reactions(module, pair.promise) {
                        return Err(self.module_alloc_failure(module, failure));
                    }
                    pending_deps += 1;
                }
                Err(error) => match self.finish_module_evaluation(module, Err(error)) {
                    Err(error) => return Err(error),
                    Ok(_) => unreachable!("a dependency failure stays an error"),
                },
            }
        }
        Ok((pending_deps, pending_pair))
    }

    /// Settles an allocation failure while starting or awaiting module
    /// evaluation: fatal kinds abort back to retryable [`ModuleState::Unevaluated`].
    pub(super) fn module_alloc_failure(
        &mut self,
        module: ModuleId,
        failure: EvalFailure,
    ) -> RuntimeError {
        let error = self.module_eval_failure(module, failure);
        match self.finish_module_evaluation(module, Err(error)) {
            Err(error) => error,
            Ok(_) => unreachable!("an allocation failure stays an error"),
        }
    }

    pub(crate) fn begin_module_evaluation(
        &mut self,
        module: ModuleId,
    ) -> Result<ModuleEvaluation, RuntimeError> {
        match self.registry.modules[module.get() as usize].state.clone() {
            ModuleState::Evaluating | ModuleState::EvaluatingAsync { .. } => {
                return Ok(ModuleEvaluation::Cycle);
            }
            ModuleState::Evaluated(result) => return Ok(ModuleEvaluation::Evaluated(result)),
            ModuleState::Unevaluated => {}
        }
        self.registry.modules[module.get() as usize].state = ModuleState::Evaluating;

        let mut dependencies = Vec::new();
        for (edge_index, edge) in self
            .program_module(module)
            .edges
            .iter()
            .copied()
            .enumerate()
        {
            if !edge.kind.has_static() {
                continue;
            }
            match edge.target {
                EdgeTarget::Local(dependency) => dependencies.push(dependency),
                EdgeTarget::External
                    if self
                        .external_specifier(module, EdgeId::new(edge_index as u32))
                        .is_some() => {}
                EdgeTarget::External => {
                    let error = self.program_error(
                        module,
                        RuntimeErrorKind::ExternalModuleUnavailable {
                            module,
                            edge: EdgeId::new(edge_index as u32),
                        },
                    );
                    self.settle_module_evaluation(module, Err(error.clone()));
                    return Err(error);
                }
            }
        }
        Ok(ModuleEvaluation::Ready(dependencies))
    }

    pub(crate) fn finish_module_evaluation(
        &mut self,
        module: ModuleId,
        result: Result<Execution, RuntimeError>,
    ) -> Result<Execution, RuntimeError> {
        let stored = result.as_ref().map(|_| ()).map_err(Clone::clone);
        self.settle_module_evaluation(module, stored);
        result
    }

    pub(crate) fn settle_module_evaluation(
        &mut self,
        module: ModuleId,
        result: Result<(), RuntimeError>,
    ) {
        // Settled exactly once: an async terminal turn writes the terminal
        // state itself, and a later duplicate write (for example a native
        // caller's `finish_module_evaluation` after `run_module_entry`)
        // carries the identical stored result.
        if matches!(
            self.registry.modules[module.get() as usize].state,
            ModuleState::Evaluated(_)
        ) {
            return;
        }
        // A fatal error stores nothing, and it can reach a module that an inner turn
        // already aborted, so it comes before the check of the state.
        if matches!(&result, Err(error) if !matches!(error.kind, RuntimeErrorKind::UncaughtThrow { .. }))
        {
            self.abort_module_evaluation(module);
            return;
        }
        debug_assert!(
            matches!(
                self.registry.modules[module.get() as usize].state,
                ModuleState::Evaluating | ModuleState::EvaluatingAsync { .. }
            ),
            "only an in-flight module settles"
        );
        self.registry.modules[module.get() as usize].state = ModuleState::Evaluated(result);
    }

    pub(crate) fn abort_module_evaluation(&mut self, module: ModuleId) {
        if matches!(
            self.registry.modules[module.get() as usize].state,
            ModuleState::Evaluating | ModuleState::EvaluatingAsync { .. }
        ) {
            self.registry.modules[module.get() as usize].state = ModuleState::Unevaluated;
        }
    }

    pub(crate) fn constant_text(&self, module: ModuleId, id: ConstantId) -> &EcmaString {
        match &self.module_code(module).constants()[id.get() as usize] {
            Constant::String(text) => text,
            _ => unreachable!("verified module names are strings"),
        }
    }

    pub(super) fn program_error(&self, module: ModuleId, kind: RuntimeErrorKind) -> RuntimeError {
        let code = self.module_code(module);
        let function = code.entry().get() as usize;
        let instruction = code.functions()[function]
            .code()
            .first()
            .copied()
            .unwrap_or(Instruction::Halt);
        RuntimeError {
            kind,
            function: FunctionId::new(function as u32),
            pc: Pc::new(0),
            source: RuntimeSource {
                function_name: None,
                instruction,
            },
        }
    }
}
