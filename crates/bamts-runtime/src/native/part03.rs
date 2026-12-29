use super::*;

impl<'m, 'h, H: Host> NativeEngine<'m, 'h, H> {
    pub(super) fn dispose_capture_active(
        &self,
        source: Value,
        hint: u32,
    ) -> Result<(Value, u32), InvokeOutcome> {
        if matches!(source.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return Ok((Value::UNDEFINED, 0));
        }
        if !self.machine.borrow().is_object(source) {
            return Err(InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "disposable resource is not an object",
                },
            ));
        }

        let async_hint = match hint {
            0 => false,
            1 => true,
            _ => {
                return Err(self.failure_outcome(EvalFailure::Runtime(
                    RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    },
                )));
            }
        };
        let symbol = if async_hint {
            self.machine
                .borrow()
                .intrinsics
                .builtins
                .symbol_async_dispose()
        } else {
            self.machine.borrow().intrinsics.builtins.symbol_dispose()
        };
        let key = match self.machine.borrow_mut().property_key_from_value(symbol) {
            Ok(key) => key,
            Err(failure) => return Err(self.failure_outcome(failure)),
        };
        let method = match self.get_outcome(
            self.machine
                .borrow_mut()
                .internal_get(source, &key, source)
                .map(crate::GetOutcome::Value),
            source,
        ) {
            InvokeOutcome::Value(method) => method,
            outcome => return Err(outcome),
        };
        if !matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            let callable = match self.machine.borrow().is_callable(method) {
                Ok(callable) => callable,
                Err(failure) => return Err(self.failure_outcome(failure)),
            };
            return callable.then_some((method, 1)).ok_or(InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "disposal method is not callable",
                },
            ));
        }
        if !async_hint {
            return Err(InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "disposal method is not callable",
                },
            ));
        }

        let symbol = self.machine.borrow().intrinsics.builtins.symbol_dispose();
        let key = match self.machine.borrow_mut().property_key_from_value(symbol) {
            Ok(key) => key,
            Err(failure) => return Err(self.failure_outcome(failure)),
        };
        let method = match self.get_outcome(
            self.machine
                .borrow_mut()
                .internal_get(source, &key, source)
                .map(crate::GetOutcome::Value),
            source,
        ) {
            InvokeOutcome::Value(method) => method,
            outcome => return Err(outcome),
        };
        let callable = match self.machine.borrow().is_callable(method) {
            Ok(callable) => callable,
            Err(failure) => return Err(self.failure_outcome(failure)),
        };
        callable.then_some((method, 2)).ok_or(InvokeOutcome::Threw(
            Value::UNDEFINED,
            ThrowOrigin::TypeError {
                operation: "disposal method is not callable",
            },
        ))
    }

    pub(super) fn get_iterator_active(
        &self,
        source: Value,
        kind: bamts_bytecode::IteratorKind,
    ) -> InvokeOutcome {
        if kind == bamts_bytecode::IteratorKind::Keys {
            let created = self.machine.borrow_mut().create_iterator(source, kind);
            return self.eval_outcome(created);
        }
        let symbol = match kind {
            bamts_bytecode::IteratorKind::Async => self
                .machine
                .borrow()
                .intrinsics
                .builtins
                .symbol_async_iterator(),
            bamts_bytecode::IteratorKind::Sync => {
                self.machine.borrow().intrinsics.builtins.symbol_iterator()
            }
            bamts_bytecode::IteratorKind::Keys => unreachable!("keys handled above"),
        };
        let key = match self.machine.borrow_mut().property_key_from_value(symbol) {
            Ok(key) => key,
            Err(failure) => return self.failure_outcome(failure),
        };
        let method = self
            .machine
            .borrow_mut()
            .internal_get(source, &key, source)
            .map(crate::GetOutcome::Value);
        let mut method = match self.get_outcome(method, source) {
            InvokeOutcome::Value(method) => method,
            other => return other,
        };
        let mut from_sync = false;
        if kind == bamts_bytecode::IteratorKind::Async
            && matches!(method, Value::UNDEFINED | Value::NULL)
        {
            from_sync = true;
            let symbol = self.machine.borrow().intrinsics.builtins.symbol_iterator();
            let key = match self.machine.borrow_mut().property_key_from_value(symbol) {
                Ok(key) => key,
                Err(failure) => return self.failure_outcome(failure),
            };
            let fallback = self
                .machine
                .borrow_mut()
                .internal_get(source, &key, source)
                .map(crate::GetOutcome::Value);
            method = match self.get_outcome(fallback, source) {
                InvokeOutcome::Value(method) => method,
                other => return other,
            };
        }
        match self.machine.borrow().is_callable(method) {
            Ok(true) => {}
            Ok(false) => {
                return InvokeOutcome::Threw(
                    Value::UNDEFINED,
                    ThrowOrigin::TypeError {
                        operation: "value is not iterable",
                    },
                );
            }
            Err(failure) => return self.failure_outcome(failure),
        }
        let iterator = match self.invoke_callee(method, source, &[], Value::UNDEFINED) {
            InvokeOutcome::Value(iterator) => iterator,
            other => return other,
        };
        if !self.machine.borrow().is_object(iterator) {
            return InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "iterator method returned a non-object",
                },
            );
        }
        let next = match self.get_ascii(iterator, "next") {
            InvokeOutcome::Value(next) => next,
            other => return other,
        };
        let created = if from_sync {
            self.machine
                .borrow_mut()
                .create_async_from_sync_iterator(iterator, next)
        } else {
            self.machine
                .borrow_mut()
                .create_protocol_iterator(iterator, next)
        };
        self.eval_outcome(created)
    }

    pub(super) fn iterator_step_active(&self, iterator: Value) -> Result<Value, InvokeOutcome> {
        let prepared = self.machine.borrow_mut().prepare_iterator_next(iterator);
        match prepared {
            Ok(IteratorNextPrepared::Ready { done, value }) => {
                let result = self.machine.borrow_mut().iterator_result(value, done);
                result.map_err(|failure| self.failure_outcome(failure))
            }
            Ok(IteratorNextPrepared::Call { callee, this_value }) => {
                match self.invoke_callee(callee, this_value, &[], Value::UNDEFINED) {
                    InvokeOutcome::Value(result) => Ok(result),
                    other => Err(other),
                }
            }
            Ok(IteratorNextPrepared::AsyncFromSyncCall { callee, this_value }) => {
                let call = match self.invoke_callee(callee, this_value, &[], Value::UNDEFINED) {
                    InvokeOutcome::Value(result) => Ok(result),
                    InvokeOutcome::Threw(value, origin) => {
                        Err(EvalFailure::ThrowValueOrigin { value, origin })
                    }
                    InvokeOutcome::Fatal => return Err(InvokeOutcome::Fatal),
                };
                self.machine
                    .borrow_mut()
                    .async_from_sync_continuation(this_value, call)
                    .map_err(|failure| self.failure_outcome(failure))
            }
            Err(failure) => Err(self.failure_outcome(failure)),
        }
    }

    pub(super) fn close_iterator_active(
        &self,
        frame: &mut NativeFrame<'_>,
        iterator: Value,
        mode: u32,
        called_reg: u32,
    ) -> Result<Value, InvokeOutcome> {
        frame.set_register(called_reg, Value::FALSE);
        let preserve_abrupt = mode == 1;
        let map_outcome = |outcome| match outcome {
            InvokeOutcome::Value(value) => Ok(value),
            InvokeOutcome::Fatal => Err(InvokeOutcome::Fatal),
            InvokeOutcome::Threw(_, _) if preserve_abrupt => Ok(Value::UNDEFINED),
            InvokeOutcome::Threw(value, origin) => Err(InvokeOutcome::Threw(value, origin)),
        };
        let target = match self.machine.borrow_mut().iterator_close_target(iterator) {
            Ok(Some(target)) => target,
            Ok(None) => return Ok(Value::UNDEFINED),
            Err(failure) => return map_outcome(self.failure_outcome(failure)),
        };
        let close = match self.get_ascii(target, "return") {
            InvokeOutcome::Value(close) => close,
            outcome => return map_outcome(outcome),
        };
        if matches!(close.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return Ok(Value::UNDEFINED);
        }
        let callable = match self.machine.borrow().is_callable(close) {
            Ok(callable) => callable,
            Err(failure) => return map_outcome(self.failure_outcome(failure)),
        };
        if !callable {
            return map_outcome(InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "iterator return method is not callable",
                },
            ));
        }
        frame.set_register(called_reg, Value::TRUE);
        map_outcome(self.invoke_callee(close, target, &[], Value::UNDEFINED))
    }

    pub(super) fn iterator_result_active(
        &self,
        result: Value,
    ) -> Result<(bool, Value), InvokeOutcome> {
        if !self.machine.borrow().is_object(result) {
            return Err(InvokeOutcome::Threw(
                Value::UNDEFINED,
                ThrowOrigin::TypeError {
                    operation: "iterator result is not an object",
                },
            ));
        }
        let done = match self.get_ascii(result, "done") {
            InvokeOutcome::Value(done) => done,
            other => return Err(other),
        };
        if self.machine.borrow().truthy(done) {
            return Ok((true, Value::UNDEFINED));
        }
        let value = match self.get_ascii(result, "value") {
            InvokeOutcome::Value(value) => value,
            other => return Err(other),
        };
        Ok((false, value))
    }

    pub(super) fn iterator_next_active(
        &self,
        iterator: Value,
    ) -> Result<(bool, Value), InvokeOutcome> {
        // Fused sync consumption reads the raw result directly; the
        // async-from-sync adapter wraps only the `for await` step path.
        let prepared = self.machine.borrow_mut().prepare_iterator_next(iterator);
        let result = match prepared {
            Ok(IteratorNextPrepared::Ready { done, value }) => self
                .machine
                .borrow_mut()
                .iterator_result(value, done)
                .map_err(|failure| self.failure_outcome(failure))?,
            Ok(IteratorNextPrepared::Call { callee, this_value })
            | Ok(IteratorNextPrepared::AsyncFromSyncCall { callee, this_value }) => {
                match self.invoke_callee(callee, this_value, &[], Value::UNDEFINED) {
                    InvokeOutcome::Value(result) => result,
                    other => return Err(other),
                }
            }
            Err(failure) => return Err(self.failure_outcome(failure)),
        };
        self.iterator_result_active(result)
    }

    pub(super) fn array_extend_active(&self, array: Value, iterable: Value) -> InvokeOutcome {
        // The iteration runs user code, and only these locals hold its operands.
        let mark = self
            .machine
            .borrow_mut()
            .hold_temporaries(&[array, iterable]);
        let outcome = self.drain_iterable_into(array, iterable);
        self.machine.borrow_mut().release_temporaries(mark);
        outcome
    }

    pub(super) fn drain_iterable_into(&self, array: Value, iterable: Value) -> InvokeOutcome {
        let iterator = match self.get_iterator_active(iterable, bamts_bytecode::IteratorKind::Sync)
        {
            InvokeOutcome::Value(iterator) => iterator,
            other => return other,
        };
        self.machine.borrow_mut().hold_temporaries(&[iterator]);
        loop {
            let (done, value) = match self.iterator_next_active(iterator) {
                Ok(step) => step,
                Err(outcome) => return outcome,
            };
            if done {
                return InvokeOutcome::Value(Value::UNDEFINED);
            }
            if let Err(failure) = self.machine.borrow_mut().array_push(array, value) {
                return self.failure_outcome(failure);
            }
        }
    }

    pub(super) fn start_reference_generator(
        &self,
        start: GeneratorStart,
    ) -> Option<GeneratorResume> {
        let target = start.target;
        let context = start.context;
        let index = target.function.get() as usize;
        let handle = self.code_ref(target.module);
        let code = handle.code(target.module);
        let register_count = code.functions()[index].register_count() as usize;
        let mut registers = self.seed_registers(code, index, &start.captures, &start.args);
        if let Err(kind) = self
            .machine
            .borrow_mut()
            .reserve_suspended_activation_registers(register_count)
        {
            self.pending_fatal_kind.set(Some(kind));
            return None;
        }
        if let Err(kind) = self.machine.borrow_mut().enter_native_generator() {
            self.machine
                .borrow_mut()
                .release_suspended_activation_registers(register_count);
            self.pending_fatal_kind.set(Some(kind));
            return None;
        }
        self.activations.borrow_mut().push(Activation {
            this_value: start.this_value,
            new_target: start.new_target,
            args: start.args.clone(),
            arguments_object: None,
            pending_resume: None,
            target,
        });
        self.push_native_roots(&registers);
        let previous = {
            let mut machine = self.machine.borrow_mut();
            std::mem::replace(&mut machine.context_global, context)
        };
        let completion = self.run_frame(
            target.module,
            index,
            code,
            &mut registers,
            FrameDrive::GeneratorStart,
        );
        self.machine.borrow_mut().context_global = previous;
        self.pop_native_roots();
        let activation = self
            .activations
            .borrow_mut()
            .pop()
            .expect("generator activation exists");
        self.machine.borrow_mut().leave_native_generator();
        self.finish_reference_generator(target, registers, activation, context, completion)
    }

    pub(super) fn resume_reference_generator(
        &self,
        mut suspended: SuspendedActivation,
        completion: GeneratorCompletion,
    ) -> Option<GeneratorResume> {
        let target = suspended.target;
        let context = suspended.context;
        let index = target.function.get() as usize;
        let handle = self.code_ref(target.module);
        let code = handle.code(target.module);
        let register_count = suspended.registers.len();
        if let Err(kind) = self.machine.borrow_mut().enter_native_generator() {
            self.machine
                .borrow_mut()
                .release_suspended_activation_registers(register_count);
            self.pending_fatal_kind.set(Some(kind));
            return None;
        }
        self.activations.borrow_mut().push(Activation {
            this_value: suspended.this_value,
            new_target: suspended.new_target,
            args: suspended.args.clone(),
            arguments_object: suspended.arguments_object,
            pending_resume: None,
            target,
        });
        self.push_native_roots(&suspended.registers);
        let previous = {
            let mut machine = self.machine.borrow_mut();
            std::mem::replace(&mut machine.context_global, context)
        };
        let completion = self.run_frame(
            target.module,
            index,
            code,
            &mut suspended.registers,
            FrameDrive::GeneratorResume {
                token: suspended.resume_token,
                completion,
            },
        );
        self.machine.borrow_mut().context_global = previous;
        self.pop_native_roots();
        let activation = self
            .activations
            .borrow_mut()
            .pop()
            .expect("generator activation exists");
        self.machine.borrow_mut().leave_native_generator();
        self.finish_reference_generator(
            target,
            suspended.registers,
            activation,
            context,
            completion,
        )
    }

    pub(super) fn finish_reference_generator(
        &self,
        target: crate::RuntimeFunction,
        registers: Vec<Value>,
        activation: Activation,
        context: Option<Value>,
        completion: Result<FrameCompletion, RuntimeError>,
    ) -> Option<GeneratorResume> {
        let register_count = registers.len();
        match completion {
            Ok(FrameCompletion::Suspend(value, resume_token)) => Some(GeneratorResume::Yield {
                value,
                activation: SuspendedActivation {
                    target,
                    registers,
                    this_value: activation.this_value,
                    new_target: activation.new_target,
                    args: activation.args,
                    arguments_object: activation.arguments_object,
                    context,
                    resume_token,
                },
            }),
            Ok(FrameCompletion::Normal(value)) => {
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                Some(GeneratorResume::Return(value))
            }
            Ok(FrameCompletion::Unwind(value, origin, _)) => {
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                Some(GeneratorResume::Throw { value, origin })
            }
            Err(error) => {
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                self.pending_error.set(Some(error));
                None
            }
        }
    }

    pub(super) fn start_linked_generator(&self, start: GeneratorStart) -> Option<GeneratorResume> {
        let index = start.target.function.get() as usize;
        let handle = self.code_ref(start.target.module);
        let code = handle.code(start.target.module);
        let registers = self.seed_registers(code, index, &start.captures, &start.args);
        if let Err(kind) = self
            .machine
            .borrow_mut()
            .reserve_suspended_activation_registers(registers.len())
        {
            self.pending_fatal_kind.set(Some(kind));
            return None;
        }
        self.drive_linked_generator(
            SuspendedActivation {
                target: start.target,
                registers,
                this_value: start.this_value,
                new_target: start.new_target,
                args: start.args,
                arguments_object: None,
                context: start.context,
                resume_token: 0,
            },
            None,
        )
    }

    pub(super) fn resume_linked_generator(
        &self,
        activation: SuspendedActivation,
        completion: GeneratorCompletion,
    ) -> Option<GeneratorResume> {
        self.drive_linked_generator(activation, Some(completion))
    }

    pub(super) fn drive_linked_generator(
        &self,
        mut suspended: SuspendedActivation,
        pending_resume: Option<GeneratorCompletion>,
    ) -> Option<GeneratorResume> {
        let register_count = suspended.registers.len();
        if let Err(kind) = self.machine.borrow_mut().enter_native_generator() {
            self.machine
                .borrow_mut()
                .release_suspended_activation_registers(register_count);
            self.pending_fatal_kind.set(Some(kind));
            return None;
        }
        let length = match u16::try_from(register_count) {
            Ok(length) => length,
            Err(_) => {
                self.machine.borrow_mut().leave_native_generator();
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                self.pending_fatal_kind
                    .set(Some(RuntimeErrorKind::RegisterLimitExceeded {
                        limit: self.max_total_registers(),
                    }));
                return None;
            }
        };
        self.activations.borrow_mut().push(Activation {
            this_value: suspended.this_value,
            new_target: suspended.new_target,
            args: suspended.args.clone(),
            arguments_object: suspended.arguments_object,
            pending_resume,
            target: suspended.target,
        });
        self.push_native_roots(&suspended.registers);
        let handles = suspended.registers.as_mut_ptr();
        let previous = {
            let mut machine = self.machine.borrow_mut();
            std::mem::replace(&mut machine.context_global, suspended.context)
        };
        let (invoked, next_token, out) = {
            let mut shadow = ShadowFrame::new(
                std::ptr::null_mut(),
                suspended.resume_token,
                suspended.target.module.get(),
                handles,
                length,
            );
            let mut out = Completion::new(Value::UNDEFINED);
            let invoked = self.entries.invoke(
                suspended.target.module.get(),
                suspended.target.function.get(),
                &mut shadow,
                &mut out,
            );
            (invoked, shadow.bytecode_pc, out)
        };
        self.machine.borrow_mut().context_global = previous;
        self.pop_native_roots();
        let activation = self
            .activations
            .borrow_mut()
            .pop()
            .expect("generator activation exists");
        self.machine.borrow_mut().leave_native_generator();
        suspended.arguments_object = activation.arguments_object;

        match invoked {
            Ok(CompletionTag::Suspend) if next_token != 0 => {
                suspended.resume_token = next_token;
                Some(GeneratorResume::Yield {
                    value: out.value,
                    activation: suspended,
                })
            }
            Ok(CompletionTag::Normal) => {
                self.pending_throw.take();
                self.pending_fault.take();
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                Some(GeneratorResume::Return(out.value))
            }
            Ok(CompletionTag::Throw) => {
                if self.pending_fault.get().is_none() {
                    self.pending_fault
                        .set(Some((suspended.target, next_token as usize)));
                }
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                let (value, origin) = self.take_matching_throw(out.value);
                Some(GeneratorResume::Throw { value, origin })
            }
            Ok(CompletionTag::Suspend | CompletionTag::FatalTrap) => {
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                None
            }
            Err(error) => {
                self.machine
                    .borrow_mut()
                    .release_suspended_activation_registers(register_count);
                self.pending_abi_error.set(Some(error));
                None
            }
        }
    }

    /// True when this engine was built by [`run_linked_program_tiered`].
    pub(super) fn tiering_enabled(&self) -> bool {
        self.tiering.is_some()
    }

    /// Cancels every unit in the live tiering table, if any.
    pub(super) fn cancel_tiering(&self) {
        if let Some(table) = &self.tiering {
            table.borrow_mut().cancel_all();
        }
    }

    /// Surfaces cooperative cancellation as [`NativeError::Cancelled`] and
    /// freezes the tiering table so later observations stay inert.
    pub(super) fn native_cancel(&self) -> NativeError {
        self.cancel_tiering();
        NativeError::Cancelled
    }

    /// Maps a runtime error that may be a cancel checkpoint into the public
    /// cancel error when appropriate.
    pub(super) fn map_runtime_cancel(&self, error: RuntimeError) -> NativeError {
        if matches!(error.kind, RuntimeErrorKind::Cancelled) {
            self.native_cancel()
        } else {
            NativeError::Runtime(error)
        }
    }

    /// Records one invocation under the live policy and returns whether this
    /// activation must stay on the reference `execute()` path (still
    /// interpreted, or pinned).
    pub(super) fn should_interpret_unit(&self, module: ModuleId, function: FunctionId) -> bool {
        let Some(table) = &self.tiering else {
            return false;
        };
        let mut table = table.borrow_mut();
        let Some(unit) = table.get_mut(module, function) else {
            return true;
        };
        if let Some(transition) = unit.state.observe_invocation()
            && transition.to == Tier::Optimized
            && !self
                .entries
                .promote(self.program, module.get(), function.get(), &unit.profile)
        {
            unit.state.decline_optimization();
        }
        unit.state.is_pinned() || matches!(unit.state.tier(), Tier::Interpreter)
    }

    /// Ors the kinds of `operands` into the profile of instruction `pc` of the
    /// running unit.
    pub(super) fn observe_operands(&self, pc: u32, operands: &[Value]) {
        let Some(table) = &self.tiering else {
            return;
        };
        let target = self.running_function();
        let mut table = table.borrow_mut();
        let Some(unit) = table.get_mut(target.module, target.function) else {
            return;
        };
        if let Some(site) = unit.profile.get_mut(pc as usize) {
            *site = operands.iter().fold(*site, |profile, value| {
                profile.observe(SiteProfile::of(*value))
            });
        }
    }

    /// After a speculation trap, records what the failed site saw so the next
    /// optimized compile of the unit does not repeat the guess.
    pub(super) fn record_speculation_failure(
        &self,
        target: crate::RuntimeFunction,
        instruction: Instruction,
        pc: usize,
        registers: &[Value],
    ) {
        let word = |register: bamts_bytecode::Register| {
            registers
                .get(register.get() as usize)
                .copied()
                .unwrap_or(Value::UNDEFINED)
        };
        let observed = match instruction {
            Instruction::Binary { left, right, .. } => {
                SiteProfile::of(word(left)) | SiteProfile::of(word(right))
            }
            Instruction::Unary { operand, .. } => SiteProfile::of(word(operand)),
            Instruction::GetProperty { .. } | Instruction::SetProperty { .. } => SiteProfile::OTHER,
            _ => return,
        };
        let Some(table) = &self.tiering else {
            return;
        };
        let mut table = table.borrow_mut();
        if let Some(site) = table
            .get_mut(target.module, target.function)
            .and_then(|unit| unit.profile.get_mut(pc))
        {
            *site = site.observe(observed);
        }
    }

    /// Enters the compiled entry of a unit: the newest optimized artifact when
    /// the unit holds that tier, the baseline artifact otherwise.
    pub(super) fn invoke_entry(
        &self,
        module: ModuleId,
        function: FunctionId,
        shadow: &mut ShadowFrame,
        out: &mut Completion,
    ) -> Result<CompletionTag, AbiError> {
        let optimized = self.tiering.as_ref().is_some_and(|table| {
            table
                .borrow_mut()
                .get_mut(module, function)
                .is_some_and(|unit| matches!(unit.state.tier(), Tier::Optimized))
        });
        if optimized {
            self.entries
                .invoke_optimized(module.get(), function.get(), shadow, out)
        } else {
            self.entries
                .invoke(module.get(), function.get(), shadow, out)
        }
    }

    /// Polls the tiering table for an OSR decision on a taken back edge.
    pub(super) fn poll_osr_entry(
        &self,
        module: ModuleId,
        function: FunctionId,
        target: usize,
        current: usize,
    ) -> Option<bamts_native::tiering::OsrEntry> {
        if !self.tiering_enabled() || target > current {
            return None;
        }
        let table = self.tiering.as_ref()?;
        let mut table = table.borrow_mut();
        let unit = table.get_mut(module, function)?;
        unit.state
            .observe_back_edge(Pc::new(target as u32), Pc::new(current as u32))
    }

    /// Performs the compiled OSR transfer after the caller has ended its
    /// [`NativeFrame`] borrow. Reuses the same [`ShadowFrame`]/registers.
    pub(super) fn transfer_osr(
        &self,
        module: ModuleId,
        function: usize,
        shadow: &mut ShadowFrame,
        osr_pc: u32,
    ) -> Result<OsrFlow, RuntimeError> {
        let function_id = FunctionId::new(function as u32);
        shadow.bytecode_pc = 0x8000_0000u32 | osr_pc;
        if let Some(table) = &self.tiering
            && let Some(unit) = table.borrow_mut().get_mut(module, function_id)
        {
            unit.osr_entries = unit.osr_entries.saturating_add(1);
        }
        let mut out = Completion::new(Value::UNDEFINED);
        let entries = self.entries;
        let tag = with_native_ops_ref(self, || {
            entries.invoke(module.get(), function_id.get(), shadow, &mut out)
        });
        let fault_pc = if shadow.bytecode_pc & 0x8000_0000 != 0 {
            osr_pc as usize
        } else {
            shadow.bytecode_pc as usize
        };
        match tag {
            Ok(CompletionTag::Normal) => {
                self.pending_throw.take();
                self.pending_fault.take();
                Ok(OsrFlow::Done(FrameCompletion::Normal(out.value)))
            }
            Ok(CompletionTag::Throw) => {
                let target = crate::RuntimeFunction {
                    module,
                    function: function_id,
                };
                if self.pending_fault.get().is_none() {
                    self.pending_fault.set(Some((target, fault_pc)));
                }
                let (value, origin) = self.take_matching_throw(out.value);
                Ok(OsrFlow::Done(FrameCompletion::Unwind(
                    value, origin, fault_pc,
                )))
            }
            Ok(CompletionTag::Suspend) => Err(self.error_at(
                module,
                RuntimeErrorKind::InvalidValue { value: out.value },
                function,
                fault_pc,
            )),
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
                let Some(reason) = reason else {
                    if let Some(error) = self.pending_error.take() {
                        return Err(error);
                    }
                    if let Some(kind) = self.pending_fatal_kind.take() {
                        return Err(self.error_at(module, kind, function, fault_pc));
                    }
                    return Err(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue { value: out.value },
                        function,
                        fault_pc,
                    ));
                };
                if let Some(table) = &self.tiering
                    && let Some(unit) = table.borrow_mut().get_mut(module, function_id)
                {
                    let _ = unit.state.record_deopt(reason);
                }
                if matches!(reason, DeoptReason::Panic) {
                    return Err(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue { value: out.value },
                        function,
                        fault_pc,
                    ));
                }
                Ok(OsrFlow::ContinueAt(fault_pc))
            }
            Err(error) => {
                self.pending_abi_error.set(Some(error));
                Err(self.error_at(
                    module,
                    RuntimeErrorKind::InvalidValue { value: out.value },
                    function,
                    fault_pc,
                ))
            }
        }
    }

    pub(super) fn map_execute_outcome(
        &self,
        target: crate::RuntimeFunction,
        result: Result<(FrameCompletion, Vec<Value>), RuntimeError>,
    ) -> InvokeOutcome {
        match result {
            Ok((FrameCompletion::Normal(value), _)) => InvokeOutcome::Value(value),
            Ok((FrameCompletion::Unwind(value, origin, fault_pc), _)) => {
                self.pending_fault.set(Some((target, fault_pc)));
                InvokeOutcome::Threw(value, origin)
            }
            Ok((FrameCompletion::Suspend(value, _), _)) => {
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
