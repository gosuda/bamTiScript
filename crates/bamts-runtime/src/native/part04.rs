use super::*;

impl<'m, 'h, H: Host> NativeEngine<'m, 'h, H> {
    /// Invokes a compiled entry through the borrowed [`NativeEntryTable`],
    /// building a fresh child [`ShadowFrame`] over a driver-local register file.
    pub(super) fn invoke_linked(
        &self,
        target: crate::RuntimeFunction,
        captures: &[Value],
        this: Value,
        new_target: Value,
        args: &[Value],
    ) -> InvokeOutcome {
        debug_assert!(!self.is_dynamic_module(target.module));
        let index = target.function.get() as usize;
        if self.should_interpret_unit(target.module, target.function) {
            return self.map_execute_outcome(
                target,
                self.execute(
                    target.module,
                    index,
                    this,
                    new_target,
                    args.to_vec(),
                    captures,
                ),
            );
        }
        let handle = self.code_ref(target.module);
        let code = handle.code(target.module);
        let register_count = code.functions()[index].register_count() as usize;
        let mut registers = self.seed_registers(code, index, captures, args);
        let length = match u16::try_from(registers.len()) {
            Ok(length) => length,
            Err(_) => {
                let limit = self.max_total_registers();
                self.pending_fatal_kind
                    .set(Some(RuntimeErrorKind::RegisterLimitExceeded { limit }));
                return InvokeOutcome::Fatal;
            }
        };
        if let Err(kind) = self
            .machine
            .borrow_mut()
            .reserve_native_activation(register_count)
        {
            self.pending_fatal_kind.set(Some(kind));
            return InvokeOutcome::Fatal;
        }
        self.activations.borrow_mut().push(Activation {
            this_value: this,
            new_target,
            args: args.to_vec(),
            arguments_object: None,
            pending_resume: None,
            target,
        });
        self.push_native_roots(&registers);
        let handles = registers.as_mut_ptr();
        let (tag, mut out, fault_pc) = {
            let mut shadow = ShadowFrame::new(
                std::ptr::null_mut(),
                0,
                target.module.get(),
                handles,
                length,
            );
            let mut out = Completion::new(Value::UNDEFINED);
            let tag = if self.tiering_enabled() {
                with_native_ops_ref(self, || {
                    self.invoke_entry(target.module, target.function, &mut shadow, &mut out)
                })
            } else {
                self.invoke_entry(target.module, target.function, &mut shadow, &mut out)
            };
            (tag, out, shadow.bytecode_pc as usize)
        };
        let outcome = match tag {
            Ok(CompletionTag::Normal) => {
                self.pending_throw.take();
                self.pending_fault.take();
                InvokeOutcome::Value(out.value)
            }
            Ok(CompletionTag::Throw) => {
                if self.pending_fault.get().is_none() {
                    self.pending_fault.set(Some((target, fault_pc)));
                }
                let (value, origin) = self.take_matching_throw(out.value);
                InvokeOutcome::Threw(value, origin)
            }
            Ok(CompletionTag::Suspend) => InvokeOutcome::Fatal,
            Ok(CompletionTag::FatalTrap) => {
                let pending_error = self.pending_error.take();
                let pending_fatal_kind = self.pending_fatal_kind.take();
                let pending_abi_error = self.pending_abi_error.take();
                let can_classify = pending_error.is_none()
                    && pending_fatal_kind.is_none()
                    && pending_abi_error.is_none();
                if !can_classify {
                    if let Some(error) = pending_error {
                        self.pending_error.set(Some(error));
                    }
                    if let Some(kind) = pending_fatal_kind {
                        self.pending_fatal_kind.set(Some(kind));
                    }
                    if let Some(error) = pending_abi_error {
                        self.pending_abi_error.set(Some(error));
                    }
                }
                let reason = match (can_classify, out.value.as_int32()) {
                    (true, Some(trap_id)) => deopt_reason(CompletionTag::FatalTrap, trap_id),
                    _ => None,
                };
                match reason {
                    Some(reason) => {
                        if let Some(table) = &self.tiering
                            && let Some(unit) =
                                table.borrow_mut().get_mut(target.module, target.function)
                        {
                            let _ = unit.state.record_deopt(reason);
                        }
                        if matches!(reason, DeoptReason::Speculation) {
                            let handle = self.code_ref(target.module);
                            let code = handle.code(target.module);
                            if let Some(instruction) = code.functions()[index].code().get(fault_pc)
                            {
                                self.record_speculation_failure(
                                    target,
                                    *instruction,
                                    fault_pc,
                                    &registers,
                                );
                            }
                        }
                        // Panic: record deopt/pin, but do not resume this activation.
                        if matches!(reason, DeoptReason::Panic) {
                            InvokeOutcome::Fatal
                        } else {
                            // Keep Activation pushed; reconstruct at fault_pc.
                            let handle = self.code_ref(target.module);
                            let code = handle.code(target.module);
                            match self.run_frame(
                                target.module,
                                index,
                                code,
                                &mut registers,
                                FrameDrive::Resume { pc: fault_pc },
                            ) {
                                Ok(FrameCompletion::Normal(value)) => InvokeOutcome::Value(value),
                                Ok(FrameCompletion::Unwind(value, origin, unwind_pc)) => {
                                    if self.pending_fault.get().is_none() {
                                        self.pending_fault.set(Some((target, unwind_pc)));
                                    }
                                    InvokeOutcome::Threw(value, origin)
                                }
                                Ok(FrameCompletion::Suspend(value, _)) => {
                                    self.pending_fatal_kind
                                        .set(Some(RuntimeErrorKind::InvalidValue { value }));
                                    InvokeOutcome::Fatal
                                }
                                Err(error) => {
                                    if matches!(error.kind, RuntimeErrorKind::Cancelled) {
                                        self.cancel_tiering();
                                    }
                                    self.pending_error.set(Some(error));
                                    InvokeOutcome::Fatal
                                }
                            }
                        }
                    }
                    None => InvokeOutcome::Fatal,
                }
            }
            Err(error) => {
                self.pending_abi_error.set(Some(error));
                InvokeOutcome::Fatal
            }
        };
        drop(registers);
        self.pop_native_roots();
        self.activations.borrow_mut().pop();
        self.machine
            .borrow_mut()
            .release_native_activation(register_count);
        let _ = &mut out;
        outcome
    }

    pub(super) fn evaluate_import(&self, module: ModuleId) -> Result<(), ImportFailure> {
        let begun = self.machine.borrow_mut().begin_module_evaluation(module);
        let dependencies = match begun {
            Err(error) => {
                self.pending_error.set(Some(error));
                return Err(ImportFailure::Fatal);
            }
            Ok(crate::ModuleEvaluation::Cycle) => return Ok(()),
            Ok(crate::ModuleEvaluation::Evaluated(Ok(()))) => return Ok(()),
            Ok(crate::ModuleEvaluation::Evaluated(Err(error))) => {
                if matches!(error.kind, RuntimeErrorKind::UncaughtThrow { .. }) {
                    return Err(ImportFailure::Threw(error));
                }
                self.pending_error.set(Some(error));
                return Err(ImportFailure::Fatal);
            }
            Ok(crate::ModuleEvaluation::Ready(dependencies)) => dependencies,
        };
        for dependency in dependencies {
            if let Err(failure) = self.evaluate_import(dependency) {
                let mut machine = self.machine.borrow_mut();
                match &failure {
                    ImportFailure::Threw(error) => {
                        machine.settle_module_evaluation(module, Err(error.clone()));
                    }
                    ImportFailure::Fatal => machine.abort_module_evaluation(module),
                }
                return Err(failure);
            }
        }

        let function = self.module(module).entry();
        let outcome = self.invoke_runtime(
            crate::RuntimeFunction { module, function },
            &[],
            None,
            Value::UNDEFINED,
            Value::UNDEFINED,
            &[],
        );
        match outcome {
            InvokeOutcome::Value(_) => {
                self.machine
                    .borrow_mut()
                    .settle_module_evaluation(module, Ok(()));
                Ok(())
            }
            InvokeOutcome::Threw(value, origin) => {
                let error = self.error_at(
                    module,
                    RuntimeErrorKind::UncaughtThrow {
                        value,
                        origin,
                        constructor_name: None,
                        message: None,
                    },
                    function.get() as usize,
                    0,
                );
                self.machine
                    .borrow_mut()
                    .settle_module_evaluation(module, Err(error.clone()));
                Err(ImportFailure::Threw(error))
            }
            InvokeOutcome::Fatal => {
                self.machine.borrow_mut().abort_module_evaluation(module);
                Err(ImportFailure::Fatal)
            }
        }
    }

    pub(super) fn import_namespace(&self, requester: ModuleId, specifier: u32) -> HelperResult {
        let target = self
            .machine
            .borrow()
            .resolve_import(requester, ConstantId::new(specifier));
        let target = match target {
            Ok(target) => target,
            Err(kind) => return self.fatal(kind),
        };
        if let crate::ImportTarget::Local(module) = target
            && let Err(failure) = self.evaluate_import(module)
        {
            return match failure {
                ImportFailure::Threw(error) => self.fail(crate::import_failure(&error)),
                ImportFailure::Fatal => HelperResult {
                    tag: CompletionTag::FatalTrap,
                    value: Value::UNDEFINED,
                },
            };
        }
        let namespace = self
            .machine
            .borrow_mut()
            .imported_namespace(requester, target);
        match namespace {
            Ok(value) => HelperResult::normal(value),
            Err(kind) => self.fatal(kind),
        }
    }

    // -- HelperResult constructors -------------------------------------------

    pub(super) fn fatal(&self, kind: RuntimeErrorKind) -> HelperResult {
        self.pending_fatal_kind.set(Some(kind));
        HelperResult {
            tag: CompletionTag::FatalTrap,
            value: Value::UNDEFINED,
        }
    }

    /// The function the innermost activation runs.
    pub(super) fn running_function(&self) -> crate::RuntimeFunction {
        self.activations
            .borrow()
            .last()
            .expect("a helper runs inside an activation")
            .target
    }

    pub(super) fn running_is_sloppy(&self) -> bool {
        let target = self.running_function();
        self.machine
            .borrow()
            .is_sloppy(target.module, target.function.get() as usize)
    }

    pub(super) fn load_this(&self) -> HelperResult {
        let target = self.running_function();
        let this_value = self
            .activations
            .borrow()
            .last()
            .map_or(Value::UNDEFINED, |activation| activation.this_value);
        let bound = self.machine.borrow_mut().bind_this(
            target.module,
            target.function.get() as usize,
            this_value,
        );
        match bound {
            Ok(value) => {
                if let Some(activation) = self.activations.borrow_mut().last_mut() {
                    activation.this_value = value;
                }
                HelperResult::normal(value)
            }
            Err(failure) => self.fail(failure),
        }
    }

    pub(super) fn fail(&self, failure: EvalFailure) -> HelperResult {
        match failure {
            EvalFailure::Throw(origin) => {
                self.pending_throw.set(Some(PendingThrow {
                    value: Value::UNDEFINED,
                    origin,
                }));
                HelperResult::throw(Value::UNDEFINED)
            }
            EvalFailure::ThrowValue(value) => {
                self.pending_throw.set(Some(PendingThrow {
                    value,
                    origin: ThrowOrigin::Bytecode,
                }));
                HelperResult::throw(value)
            }
            EvalFailure::ThrowValueOrigin { value, origin } => {
                self.pending_throw.set(Some(PendingThrow { value, origin }));
                HelperResult::throw(value)
            }
            EvalFailure::Runtime(kind) => self.fatal(kind),
        }
    }

    pub(super) fn eval_result(&self, result: Result<Value, EvalFailure>) -> HelperResult {
        match result {
            Ok(value) => HelperResult::normal(value),
            Err(failure) => self.fail(failure),
        }
    }

    pub(super) fn outcome_result(&self, outcome: InvokeOutcome) -> HelperResult {
        match outcome {
            InvokeOutcome::Value(value) => HelperResult::normal(value),
            InvokeOutcome::Threw(value, origin) => {
                self.pending_throw.set(Some(PendingThrow { value, origin }));
                HelperResult::throw(value)
            }
            InvokeOutcome::Fatal => HelperResult {
                tag: CompletionTag::FatalTrap,
                value: Value::UNDEFINED,
            },
        }
    }

    pub(super) fn validated(&self, value: Value) -> HelperResult {
        HelperResult::normal(value)
    }

    pub(super) fn allocated(&self, entry: HeapEntry) -> HelperResult {
        let result = self.machine.borrow_mut().allocate(entry);
        match result {
            Ok(value) => HelperResult::normal(value),
            Err(kind) => self.fatal(kind),
        }
    }

    pub(super) fn constant_text(&self, module: ModuleId, id: u32) -> EcmaString {
        self.machine
            .borrow()
            .constant_text(module, ConstantId::new(id))
            .clone()
    }

    /// Materializes the `arguments` object for the current activation, caching it.
    pub(super) fn load_arguments(&self) -> HelperResult {
        let args = match self.activations.borrow().last() {
            Some(activation) => activation.args.clone(),
            None => return HelperResult::normal(Value::UNDEFINED),
        };
        if let Some(existing) = self
            .activations
            .borrow()
            .last()
            .and_then(|activation| activation.arguments_object)
        {
            return HelperResult::normal(existing);
        }
        let prototype = self.machine.borrow().intrinsics.array_prototype;
        let sloppy = self.running_is_sloppy();
        let properties = self.machine.borrow_mut().arguments_properties(sloppy);
        let allocated = self.machine.borrow_mut().allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&args),
            elements: args,
            properties,
            prototype: Some(prototype),
            extensible: true,
            length_writable: true,
        });
        let value = match allocated {
            Ok(value) => value,
            Err(kind) => return self.fatal(kind),
        };
        if let Some(activation) = self.activations.borrow_mut().last_mut() {
            activation.arguments_object = Some(value);
        }
        HelperResult::normal(value)
    }

    /// `Construct`/`ConstructWithNewTarget`: allocate the instance with
    /// `new_target`'s `prototype`, invoke with `new.target`, and override a
    /// non-object return with the instance — the shared construct semantics,
    /// over native activations. The legacy tag-12 path passes `callee` as
    /// `new_target`.
    pub(super) fn construct(
        &self,
        callee: Value,
        new_target: Value,
        arguments: &[Value],
    ) -> HelperResult {
        let mut callee = callee;
        let mut new_target = new_target;
        let mut arguments = Cow::Borrowed(arguments);
        if matches!(
            self.machine.borrow().callee_kind(callee),
            Ok(CalleeKind::Bound)
        ) {
            let bound = self.machine.borrow().flatten_bound(
                callee,
                Value::UNDEFINED,
                arguments.as_ref(),
                new_target,
            );
            match bound {
                Ok(bound) => {
                    // BoundFunction [[Construct]] forwards through each wrapper;
                    // flatten_bound already applied the recursive newTarget rule.
                    new_target = bound.new_target;
                    callee = bound.target;
                    arguments = Cow::Owned(bound.arguments);
                }
                Err(kind) => return self.fatal(kind),
            }
        }
        let kind = self.machine.borrow().callee_kind(callee);
        match kind {
            Ok(CalleeKind::Builtin { id })
                if !self
                    .machine
                    .borrow()
                    .intrinsics
                    .builtins
                    .is_constructable(id) =>
            {
                self.pending_throw.set(Some(PendingThrow {
                    value: Value::UNDEFINED,
                    origin: ThrowOrigin::TypeError {
                        operation: "construct",
                    },
                }));
                HelperResult::throw(Value::UNDEFINED)
            }
            Ok(CalleeKind::Builtin { id }) => {
                let result = self.machine.borrow_mut().call_builtin_with_new_target(
                    id,
                    Value::UNDEFINED,
                    arguments.as_ref(),
                    true,
                    new_target,
                );
                match result {
                    Ok(BuiltinOutcome::Value(value)) => HelperResult::normal(value),
                    Ok(
                        BuiltinOutcome::Call { .. }
                        | BuiltinOutcome::GeneratorResume { .. }
                        | BuiltinOutcome::AsyncGeneratorResume { .. },
                    ) => {
                        self.pending_throw.set(Some(PendingThrow {
                            value: Value::UNDEFINED,
                            origin: ThrowOrigin::TypeError {
                                operation: "construct",
                            },
                        }));
                        HelperResult::throw(Value::UNDEFINED)
                    }
                    Err(failure) => self.fail(failure),
                }
            }
            Ok(CalleeKind::Proxy) => {
                let outcome = crate::builtins::proxy::construct(
                    &mut self.machine.borrow_mut(),
                    callee,
                    arguments.as_ref(),
                    new_target,
                );
                self.outcome_result(self.eval_outcome(outcome))
            }
            Ok(CalleeKind::ProxyRevoker) => {
                self.pending_throw.set(Some(PendingThrow {
                    value: Value::UNDEFINED,
                    origin: ThrowOrigin::TypeError {
                        operation: "construct",
                    },
                }));
                HelperResult::throw(Value::UNDEFINED)
            }
            Ok(CalleeKind::Runtime {
                target,
                captures,
                context,
            }) => {
                let flags = {
                    let handle = self.code_ref(target.module);
                    handle.code(target.module).functions()[target.function.get() as usize].flags()
                };
                if !flags.is_constructable {
                    self.pending_throw.set(Some(PendingThrow {
                        value: Value::UNDEFINED,
                        origin: ThrowOrigin::TypeError {
                            operation: "construct",
                        },
                    }));
                    return HelperResult::throw(Value::UNDEFINED);
                }
                let instance = {
                    let allocated = self
                        .machine
                        .borrow_mut()
                        .allocate_constructed_receiver(new_target);
                    match allocated {
                        Ok(value) => value,
                        Err(failure) => return self.fail(failure),
                    }
                };
                let outcome = self.invoke_runtime(
                    target,
                    &captures,
                    context,
                    instance,
                    new_target,
                    arguments.as_ref(),
                );
                match outcome {
                    InvokeOutcome::Value(returned) => {
                        let is_object = self.machine.borrow().is_object(returned);
                        HelperResult::normal(if is_object { returned } else { instance })
                    }
                    other => self.outcome_result(other),
                }
            }
            Ok(CalleeKind::Bound) => self.fatal(RuntimeErrorKind::InvalidValue { value: callee }),
            Ok(CalleeKind::NotCallable) => {
                self.pending_throw.set(Some(PendingThrow {
                    value: Value::UNDEFINED,
                    origin: ThrowOrigin::TypeError {
                        operation: "construct",
                    },
                }));
                HelperResult::throw(Value::UNDEFINED)
            }
            Err(kind) => self.fatal(kind),
        }
    }

    pub(super) fn run_linked(&mut self) -> Result<ExecutionOutcome, NativeError> {
        let result = (|| {
            if self.cancel.is_cancelled() {
                return Err(self.native_cancel());
            }
            self.machine.borrow_mut().instantiate_modules()?;
            let module = self.program.entry();
            let execution = if self.machine.borrow().module_graph_suspends(module) {
                self.machine
                    .borrow_mut()
                    .evaluate_instantiated_module(module)
                    .map_err(NativeError::Runtime)?
            } else {
                self.evaluate_linked_module(module)?.ok_or_else(|| {
                    let function = self.module(module).entry().get() as usize;
                    NativeError::Runtime(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidVerifiedProgram {
                            module,
                            instruction: Instruction::Halt,
                        },
                        function,
                        0,
                    ))
                })?
            };
            let mut outcome = execution.outcome;
            if self.machine.borrow().exiting {
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                outcome.exit_code = self.machine.borrow().exiting_exit_code(outcome.exit_code);
            } else {
                self.machine
                    .borrow_mut()
                    .run_to_quiescence()
                    .map_err(NativeError::Runtime)?;
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                outcome.exit_code = self.machine.borrow().effective_exit_code(outcome.exit_code);
            }
            Ok(outcome)
        })();
        self.machine.borrow_mut().clear_kept_alive_for_job();
        if self.machine.borrow().exiting
            && matches!(
                &result,
                Err(NativeError::Cancelled)
                    | Err(NativeError::Runtime(RuntimeError {
                        kind: RuntimeErrorKind::Cancelled,
                        ..
                    }))
            )
        {
            self.machine.borrow_mut().cancel_pending_timers_on_exit();
            let exit_code = self
                .machine
                .borrow()
                .exiting_exit_code(self.exit_code.get());
            return Ok(ExecutionOutcome {
                stdout: self.stdout.borrow().clone(),
                exit_code,
            });
        }
        if result.is_err() {
            self.machine.borrow_mut().cancel_pending_timers_on_exit();
        }
        if let Err(NativeError::Runtime(error)) = &result {
            let mut error = error.clone();
            self.machine.borrow_mut().enrich_uncaught_throw(&mut error);
            return Err(NativeError::Runtime(error));
        }
        result
    }

    pub(super) fn evaluate_linked_module(
        &mut self,
        module: ModuleId,
    ) -> Result<Option<Execution>, NativeError> {
        let dependencies = match self.machine.borrow_mut().begin_module_evaluation(module)? {
            crate::ModuleEvaluation::Cycle => return Ok(None),
            crate::ModuleEvaluation::Evaluated(result) => {
                return result.map(|()| None).map_err(Into::into);
            }
            crate::ModuleEvaluation::Ready(dependencies) => dependencies,
        };
        for dependency in dependencies {
            match self.evaluate_linked_module(dependency) {
                Ok(_) => {}
                Err(NativeError::Runtime(error)) => {
                    let error = self
                        .machine
                        .borrow_mut()
                        .finish_module_evaluation(module, Err(error))
                        .expect_err("dependency failure remains an error");
                    return Err(NativeError::Runtime(error));
                }
                Err(error) => {
                    self.machine.borrow_mut().abort_module_evaluation(module);
                    return Err(error);
                }
            }
        }

        let result = if self.machine.borrow().module_entry_suspends(module) {
            self.machine
                .borrow_mut()
                .run_module_entry(module)
                .map_err(NativeError::Runtime)
        } else {
            self.invoke_linked_entry(module)
        };

        match result {
            Ok(execution) => self
                .machine
                .borrow_mut()
                .finish_module_evaluation(module, Ok(execution))
                .map(Some)
                .map_err(Into::into),
            Err(NativeError::Runtime(error)) => {
                let error = self
                    .machine
                    .borrow_mut()
                    .finish_module_evaluation(module, Err(error))
                    .expect_err("module failure remains an error");
                Err(NativeError::Runtime(error))
            }
            Err(error) => {
                self.machine.borrow_mut().abort_module_evaluation(module);
                Err(error)
            }
        }
    }

    pub(super) fn invoke_linked_entry(
        &mut self,
        module: ModuleId,
    ) -> Result<Execution, NativeError> {
        let code = self.module(module);
        let function_id = code.entry();
        let function = function_id.get() as usize;
        let register_count = code.functions()[function].register_count() as usize;
        if self.max_call_depth() < 1 {
            return Err(NativeError::Runtime(self.error_at(
                module,
                RuntimeErrorKind::CallDepthExceeded {
                    limit: self.max_call_depth(),
                },
                function,
                0,
            )));
        }
        if register_count > self.max_total_registers() {
            return Err(NativeError::Runtime(self.error_at(
                module,
                RuntimeErrorKind::RegisterLimitExceeded {
                    limit: self.max_total_registers(),
                },
                function,
                0,
            )));
        }
        if self.cancel.is_cancelled() {
            return Err(self.native_cancel());
        }
        // Tiered entry starts interpreted until promotion; observe first.
        if self.should_interpret_unit(module, function_id) {
            return match self.execute(
                module,
                function,
                Value::UNDEFINED,
                Value::UNDEFINED,
                Vec::new(),
                &[],
            ) {
                Ok((FrameCompletion::Normal(value), registers)) => Ok(Execution {
                    outcome: ExecutionOutcome {
                        stdout: self.stdout.borrow().clone(),
                        exit_code: self.exit_code.get(),
                    },
                    value,
                    link: value,
                    entry_registers: registers,
                }),
                Ok((FrameCompletion::Unwind(value, origin, fault_pc), _)) => {
                    Err(NativeError::Runtime(self.uncaught_throw_at(
                        module, function, fault_pc, value, origin,
                    )))
                }
                Ok((FrameCompletion::Suspend(value, _), _)) => {
                    Err(NativeError::Runtime(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue { value },
                        function,
                        0,
                    )))
                }
                Err(error) => Err(self.map_runtime_cancel(error)),
            };
        }
        let mut registers = self.seed_registers(code, function, &[], &[]);
        let length = u16::try_from(register_count).map_err(|_| {
            NativeError::Runtime(self.error_at(
                module,
                RuntimeErrorKind::RegisterLimitExceeded {
                    limit: self.max_total_registers(),
                },
                function,
                0,
            ))
        })?;
        let reserved = self
            .machine
            .borrow_mut()
            .reserve_native_activation(register_count);
        reserved.map_err(|kind| NativeError::Runtime(self.error_at(module, kind, function, 0)))?;
        self.activations.borrow_mut().push(Activation {
            this_value: Value::UNDEFINED,
            new_target: Value::UNDEFINED,
            args: Vec::new(),
            arguments_object: None,
            pending_resume: None,
            target: crate::RuntimeFunction {
                module,
                function: function_id,
            },
        });
        self.push_native_roots(&registers);
        if self.cancel.is_cancelled() {
            self.pop_native_roots();
            self.activations.borrow_mut().pop();
            self.machine
                .borrow_mut()
                .release_native_activation(register_count);
            return Err(self.native_cancel());
        }
        let handles = registers.as_mut_ptr();
        let (tag, out, fault_pc) = {
            let mut shadow =
                ShadowFrame::new(std::ptr::null_mut(), 0, module.get(), handles, length);
            let mut out = Completion::new(Value::UNDEFINED);
            let tag = with_native_ops_ref(&*self, || {
                self.invoke_entry(module, function_id, &mut shadow, &mut out)
            });
            (tag, out, shadow.bytecode_pc as usize)
        };
        let finish = |engine: &Self, register_count: usize| {
            engine.pop_native_roots();
            engine.activations.borrow_mut().pop();
            engine
                .machine
                .borrow_mut()
                .release_native_activation(register_count);
        };
        let result = match tag {
            Ok(CompletionTag::Normal) => {
                self.pending_throw.take();
                self.pending_fault.take();
                let execution = Execution {
                    outcome: ExecutionOutcome {
                        stdout: self.stdout.borrow().clone(),
                        exit_code: self.exit_code.get(),
                    },
                    value: out.value,
                    link: out.value,
                    entry_registers: registers,
                };
                finish(self, register_count);
                Ok(execution)
            }
            Ok(CompletionTag::Throw) => {
                let (value, origin) = self.take_matching_throw(out.value);
                let error = NativeError::Runtime(
                    self.uncaught_throw_at(module, function, fault_pc, value, origin),
                );
                drop(registers);
                finish(self, register_count);
                Err(error)
            }
            Ok(CompletionTag::Suspend) => {
                let error = if let Some(error) = self.pending_abi_error.take() {
                    NativeError::Abi(error)
                } else if let Some(error) = self.pending_error.take() {
                    self.map_runtime_cancel(error)
                } else if let Some(kind) = self.pending_fatal_kind.take() {
                    if matches!(kind, RuntimeErrorKind::Cancelled) {
                        self.native_cancel()
                    } else {
                        NativeError::Runtime(self.error_at(module, kind, function, fault_pc))
                    }
                } else {
                    NativeError::FatalTrap { value: out.value }
                };
                drop(registers);
                finish(self, register_count);
                Err(error)
            }
            Ok(CompletionTag::FatalTrap) => {
                let pending_error = self.pending_error.take();
                let pending_fatal_kind = self.pending_fatal_kind.take();
                let pending_abi_error = self.pending_abi_error.take();
                let can_classify = pending_error.is_none()
                    && pending_fatal_kind.is_none()
                    && pending_abi_error.is_none();
                if !can_classify {
                    if let Some(error) = pending_error {
                        self.pending_error.set(Some(error));
                    }
                    if let Some(kind) = pending_fatal_kind {
                        self.pending_fatal_kind.set(Some(kind));
                    }
                    if let Some(error) = pending_abi_error {
                        self.pending_abi_error.set(Some(error));
                    }
                }
                let reason = match (can_classify, out.value.as_int32()) {
                    (true, Some(trap_id)) => deopt_reason(CompletionTag::FatalTrap, trap_id),
                    _ => None,
                };
                if let Some(reason) = reason {
                    if let Some(table) = &self.tiering
                        && let Some(unit) = table.borrow_mut().get_mut(module, function_id)
                    {
                        let _ = unit.state.record_deopt(reason);
                    }
                    if matches!(reason, DeoptReason::Panic) {
                        let error = NativeError::FatalTrap { value: out.value };
                        drop(registers);
                        finish(self, register_count);
                        Err(error)
                    } else {
                        let handle = self.code_ref(module);
                        let code = handle.code(module);
                        let reconstructed = self.run_frame(
                            module,
                            function,
                            code,
                            &mut registers,
                            FrameDrive::Resume { pc: fault_pc },
                        );
                        match reconstructed {
                            Ok(FrameCompletion::Normal(value)) => {
                                let execution = Execution {
                                    outcome: ExecutionOutcome {
                                        stdout: self.stdout.borrow().clone(),
                                        exit_code: self.exit_code.get(),
                                    },
                                    value,
                                    link: value,
                                    entry_registers: registers,
                                };
                                finish(self, register_count);
                                Ok(execution)
                            }
                            Ok(FrameCompletion::Unwind(value, origin, unwind_pc)) => {
                                let error =
                                    NativeError::Runtime(self.uncaught_throw_at(
                                        module, function, unwind_pc, value, origin,
                                    ));
                                drop(registers);
                                finish(self, register_count);
                                Err(error)
                            }
                            Ok(FrameCompletion::Suspend(value, _)) => {
                                let error = NativeError::Runtime(self.error_at(
                                    module,
                                    RuntimeErrorKind::InvalidValue { value },
                                    function,
                                    fault_pc,
                                ));
                                drop(registers);
                                finish(self, register_count);
                                Err(error)
                            }
                            Err(error) => {
                                let error = self.map_runtime_cancel(error);
                                drop(registers);
                                finish(self, register_count);
                                Err(error)
                            }
                        }
                    }
                } else {
                    let error = if let Some(error) = self.pending_abi_error.take() {
                        NativeError::Abi(error)
                    } else if let Some(error) = self.pending_error.take() {
                        self.map_runtime_cancel(error)
                    } else if let Some(kind) = self.pending_fatal_kind.take() {
                        if matches!(kind, RuntimeErrorKind::Cancelled) {
                            self.native_cancel()
                        } else {
                            NativeError::Runtime(self.error_at(module, kind, function, fault_pc))
                        }
                    } else {
                        NativeError::FatalTrap { value: out.value }
                    };
                    drop(registers);
                    finish(self, register_count);
                    Err(error)
                }
            }
            Err(error) => {
                drop(registers);
                finish(self, register_count);
                Err(NativeError::Abi(error))
            }
        };
        if self.cancel.is_cancelled() {
            return Err(self.native_cancel());
        }
        result
    }
    /// A call from native code. A recursion has this frame on the stack once for
    /// each level, so the call stays out of [`Self::helper`], whose frame holds the
    /// locals of every other helper.
    pub(super) fn call_helper(
        &self,
        callee: Value,
        this_value: Value,
        arguments: Value,
    ) -> HelperResult {
        let read = self.machine.borrow().arguments_from_array(arguments);
        let arguments = match read {
            Ok(arguments) => arguments,
            Err(failure) => return self.fail(failure),
        };
        let outcome = self.invoke_callee(callee, this_value, &arguments, Value::UNDEFINED);
        self.outcome_result(outcome)
    }

    /// A construction from native code, kept out of [`Self::helper`] as a call is.
    pub(super) fn construct_helper(
        &self,
        callee: Value,
        new_target: Value,
        arguments: Value,
    ) -> HelperResult {
        let read = self.machine.borrow().arguments_from_array(arguments);
        let arguments = match read {
            Ok(arguments) => arguments,
            Err(failure) => return self.fail(failure),
        };
        self.construct(callee, new_target, &arguments)
    }
}
