use super::*;

impl<'m, 'h, H: Host> NativeEngine<'m, 'h, H> {
    /// Lowers a value/heap/host opcode into the [`HelperCall`] the code
    /// generator would emit plus the destination register (if any). Reading
    /// operand registers here mirrors codegen's register loads.
    pub(super) fn lower(
        &self,
        instruction: Instruction,
        frame: &NativeFrame<'_>,
        pc: usize,
    ) -> (HelperCall, Option<u32>) {
        let register = |r: bamts_bytecode::Register| frame.register(r.get());
        let site = || u32::try_from(pc).expect("instruction index fits u32");
        match instruction {
            Instruction::LoadConst { dst, constant } => (
                HelperCall::LoadConstant {
                    const_id: constant.get(),
                },
                Some(dst.get()),
            ),
            Instruction::Unary { dst, op, operand } => (
                HelperCall::Unary {
                    op: unary_to_selector(op),
                    operand: register(operand),
                },
                Some(dst.get()),
            ),
            Instruction::Binary {
                dst,
                op,
                left,
                right,
            } => (
                HelperCall::Binary {
                    op: binary_to_selector(op),
                    left: register(left),
                    right: register(right),
                },
                Some(dst.get()),
            ),
            Instruction::CreateObject { dst } => (HelperCall::CreateObject, Some(dst.get())),
            Instruction::ToObject { dst, src } => (
                HelperCall::ToObject {
                    value: register(src),
                },
                Some(dst.get()),
            ),
            Instruction::CreateArray { dst } => (HelperCall::CreateArray, Some(dst.get())),
            Instruction::CreateCell { dst } => (HelperCall::CreateCell, Some(dst.get())),
            Instruction::CreateClosure {
                dst,
                function,
                captures,
            } => (
                HelperCall::CreateClosure {
                    function_id: function.get(),
                    captures: register(captures),
                },
                Some(dst.get()),
            ),
            Instruction::GetProperty { dst, object, key } => (
                HelperCall::GetProperty {
                    object: register(object),
                    key: register(key),
                    site: site(),
                },
                Some(dst.get()),
            ),
            Instruction::SetProperty { object, key, value } => (
                HelperCall::SetProperty {
                    object: register(object),
                    key: register(key),
                    value: register(value),
                    site: site(),
                },
                None,
            ),
            Instruction::DeleteProperty { dst, object, key } => (
                HelperCall::DeleteProperty {
                    object: register(object),
                    key: register(key),
                },
                Some(dst.get()),
            ),
            Instruction::DefineAccessor {
                object,
                key,
                accessor,
                kind,
            } => (
                HelperCall::DefineAccessor {
                    object: register(object),
                    key: register(key),
                    accessor: register(accessor),
                    kind: accessor_to_selector(kind),
                },
                None,
            ),
            Instruction::DefineDataProperty { object, key, value } => (
                HelperCall::DefineDataProperty {
                    object: register(object),
                    key: register(key),
                    value: register(value),
                },
                None,
            ),
            Instruction::LoadOwnDescriptorSlot {
                dst,
                object,
                key,
                slot,
            } => (
                HelperCall::LoadOwnDescriptorSlot {
                    object: register(object),
                    key: register(key),
                    slot: descriptor_slot_to_selector(slot),
                },
                Some(dst.get()),
            ),
            Instruction::DefineOwnDescriptorSlot {
                object,
                key,
                src,
                slot,
            } => (
                HelperCall::DefineOwnDescriptorSlot {
                    object: register(object),
                    key: register(key),
                    src: register(src),
                    slot: descriptor_slot_to_selector(slot),
                },
                None,
            ),
            Instruction::WithHasBinding { dst, object, key } => (
                HelperCall::WithHasBinding {
                    object: register(object),
                    key: register(key),
                },
                Some(dst.get()),
            ),
            Instruction::GetSuper {
                dst,
                home,
                receiver,
                key,
            } => (
                HelperCall::GetSuper {
                    home: register(home),
                    receiver: register(receiver),
                    key: register(key),
                },
                Some(dst.get()),
            ),
            Instruction::SetSuper {
                home,
                receiver,
                key,
                value,
            } => (
                HelperCall::SetSuper {
                    home: register(home),
                    receiver: register(receiver),
                    key: register(key),
                    value: register(value),
                },
                None,
            ),
            Instruction::ImportAttributes {
                dst,
                specifier,
                attributes,
            } => (
                HelperCall::ImportAttributes {
                    specifier: specifier.get(),
                    attributes: register(attributes),
                },
                Some(dst.get()),
            ),
            Instruction::ImportDynamicAttributes {
                dst,
                specifier,
                attributes,
            } => (
                HelperCall::ImportDynamicAttributes {
                    specifier: register(specifier),
                    attributes: register(attributes),
                },
                Some(dst.get()),
            ),
            Instruction::CopyDataProperties {
                target,
                source,
                excluded,
            } => (
                HelperCall::CopyDataProperties {
                    target: register(target),
                    source: register(source),
                    excluded: register(excluded),
                },
                None,
            ),
            Instruction::GetTemplateObject { dst, cooked, raw } => (
                HelperCall::GetTemplateObject {
                    cooked: register(cooked),
                    raw: register(raw),
                },
                Some(dst.get()),
            ),
            Instruction::RequireGlobalBinding { name } => {
                (HelperCall::RequireGlobalBinding { name: name.get() }, None)
            }
            Instruction::ThrowIntrinsicError { kind, message } => (
                HelperCall::ThrowIntrinsicError {
                    kind: kind.selector(),
                    message: message.get(),
                },
                None,
            ),
            Instruction::Call {
                dst,
                callee,
                this_value,
                arguments,
            } => (
                HelperCall::Call {
                    callee: register(callee),
                    this_value: register(this_value),
                    arguments: register(arguments),
                },
                Some(dst.get()),
            ),
            Instruction::Construct {
                dst,
                callee,
                arguments,
            } => (
                HelperCall::Construct {
                    callee: register(callee),
                    arguments: register(arguments),
                },
                Some(dst.get()),
            ),
            Instruction::ConstructWithNewTarget {
                dst,
                callee,
                new_target,
                arguments,
            } => (
                HelperCall::ConstructWithNewTarget {
                    callee: register(callee),
                    new_target: register(new_target),
                    arguments: register(arguments),
                },
                Some(dst.get()),
            ),
            Instruction::LoadGlobal { dst, name } => {
                (HelperCall::LoadGlobal { name: name.get() }, Some(dst.get()))
            }
            Instruction::StoreGlobal { name, value } => (
                HelperCall::StoreGlobal {
                    name: name.get(),
                    value: register(value),
                },
                None,
            ),
            Instruction::TypeOfGlobal { dst, name } => (
                HelperCall::TypeOfGlobal { name: name.get() },
                Some(dst.get()),
            ),
            Instruction::LoadThis { dst } => (HelperCall::LoadThis, Some(dst.get())),
            Instruction::LoadArguments { dst } => (HelperCall::LoadArguments, Some(dst.get())),
            Instruction::LoadNewTarget { dst } => (HelperCall::LoadNewTarget, Some(dst.get())),
            Instruction::ArrayPush { array, value } => (
                HelperCall::ArrayPush {
                    array: register(array),
                    value: register(value),
                },
                None,
            ),
            Instruction::ArrayExtend { array, iterable } => (
                HelperCall::ArrayExtend {
                    array: register(array),
                    iterable: register(iterable),
                },
                None,
            ),
            Instruction::ObjectSpread { target, source } => (
                HelperCall::ObjectSpread {
                    target: register(target),
                    source: register(source),
                },
                None,
            ),
            Instruction::SetPrototype { object, prototype } => (
                HelperCall::SetPrototype {
                    object: register(object),
                    prototype: register(prototype),
                },
                None,
            ),
            Instruction::CreatePrivateName { dst, description } => (
                HelperCall::CreatePrivateName {
                    description: description.get(),
                },
                Some(dst.get()),
            ),
            Instruction::CreateRegExp {
                dst,
                pattern,
                flags,
            } => (
                HelperCall::CreateRegExp {
                    pattern: pattern.get(),
                    flags: flags.get(),
                },
                Some(dst.get()),
            ),
            Instruction::GetIterator { dst, src, kind } => (
                HelperCall::GetIterator {
                    src: register(src),
                    kind: iterator_kind_to_selector(kind),
                },
                Some(dst.get()),
            ),
            Instruction::IteratorNext {
                done,
                value,
                iterator,
            } => (
                HelperCall::IteratorNext {
                    iterator: register(iterator),
                    done_reg: done.get(),
                    value_reg: value.get(),
                },
                None,
            ),
            Instruction::IteratorStep { dst, iterator } => (
                HelperCall::IteratorStep {
                    iterator: register(iterator),
                },
                Some(dst.get()),
            ),
            Instruction::IteratorResult {
                done,
                value,
                result,
            } => (
                HelperCall::IteratorResult {
                    result: register(result),
                    done_reg: done.get(),
                    value_reg: value.get(),
                },
                None,
            ),
            Instruction::IteratorClose {
                result,
                called,
                iterator,
                mode,
            } => (
                HelperCall::IteratorClose {
                    iterator: register(iterator),
                    mode: iterator_close_mode_to_selector(mode),
                    called_reg: called.get(),
                },
                Some(result.get()),
            ),
            Instruction::RequireCloseResult { result, called } => (
                HelperCall::RequireCloseResult {
                    result: register(result),
                    called: register(called),
                },
                None,
            ),
            Instruction::DisposeCapture {
                method,
                kind,
                src,
                hint,
            } => (
                HelperCall::DisposeCapture {
                    src: register(src),
                    hint: dispose_hint_to_selector(hint),
                    kind_reg: kind.get(),
                },
                Some(method.get()),
            ),
            Instruction::SuppressError {
                dst,
                error,
                suppressed,
            } => (
                HelperCall::SuppressError {
                    error: register(error),
                    suppressed: register(suppressed),
                },
                Some(dst.get()),
            ),
            Instruction::LoadImportMeta { dst } => (HelperCall::LoadImportMeta, Some(dst.get())),
            Instruction::Import { dst, specifier } => (
                HelperCall::Import {
                    specifier: specifier.get(),
                },
                Some(dst.get()),
            ),
            Instruction::ImportDynamic { dst, specifier } => (
                HelperCall::ImportDynamic {
                    specifier: register(specifier),
                },
                Some(dst.get()),
            ),
            Instruction::Export { name, src } => (
                HelperCall::Export {
                    name: name.get(),
                    src: register(src),
                },
                None,
            ),
            // Control-flow opcodes are handled by the driver and never lowered.
            Instruction::Move { .. }
            | Instruction::Jump { .. }
            | Instruction::JumpIfTrue { .. }
            | Instruction::JumpIfFalse { .. }
            | Instruction::Return { .. }
            | Instruction::Throw { .. }
            | Instruction::Suspend { .. }
            | Instruction::Await { .. }
            | Instruction::Halt => {
                unreachable!("control-flow opcode is not lowered to a helper call")
            }
        }
    }

    /// Interprets a [`HelperResult`] against the frame: stores a normal result
    /// into `dst`, searches handlers for a throw, or turns a trap into an error.
    pub(super) fn take_matching_throw(&self, value: Value) -> (Value, ThrowOrigin) {
        match self.pending_throw.take() {
            Some(pending) if pending.value == value => (pending.value, pending.origin),
            Some(_) | None => (value, ThrowOrigin::Bytecode),
        }
    }

    pub(super) fn apply(
        &self,
        frame: &mut NativeFrame<'_>,
        target: crate::RuntimeFunction,
        code: &Module<Verified>,
        pc: usize,
        dst: Option<u32>,
        result: HelperResult,
    ) -> Result<Flow, RuntimeError> {
        let function = target.function.get() as usize;
        match result.tag {
            CompletionTag::Normal => {
                self.pending_throw.take();
                self.pending_fault.take();
                if let Some(register) = dst {
                    frame.set_register(register, result.value);
                }
                Ok(Flow::Next)
            }
            CompletionTag::Throw => {
                let (value, origin) = self.take_matching_throw(result.value);
                self.raise(frame, code, function, pc, value, origin)
            }
            CompletionTag::Suspend => {
                // The reference driver drives `Suspend` inline; a helper never
                // returns it. Treat as a malformed completion.
                Err(self.error_at(
                    target.module,
                    RuntimeErrorKind::InvalidValue {
                        value: result.value,
                    },
                    function,
                    pc,
                ))
            }
            CompletionTag::FatalTrap => {
                if let Some(error) = self.pending_error.take() {
                    return Err(error);
                }
                let kind = self.pending_fatal_kind.take().unwrap_or({
                    RuntimeErrorKind::InvalidValue {
                        value: result.value,
                    }
                });
                Err(self.error_at(target.module, kind, function, pc))
            }
        }
    }

    /// Searches the current function's handlers covering `pc`. Binds the thrown
    /// value into the handler's catch register and jumps, or signals an unwind.
    ///
    /// A caught, still-lazy engine throw (`value == UNDEFINED`, non-`Bytecode`
    /// origin) is materialized into the realm-intrinsic error object here, so
    /// the reference backend observes the same caught value as the linked one.
    pub(super) fn raise(
        &self,
        frame: &mut NativeFrame<'_>,
        code: &Module<Verified>,
        function: usize,
        pc: usize,
        value: Value,
        origin: ThrowOrigin,
    ) -> Result<Flow, RuntimeError> {
        match crate::innermost_handler(&code.functions()[function], pc) {
            Some(handler) => {
                self.pending_fault.take();
                let target = crate::RuntimeFunction {
                    module: ModuleId::new(frame.module_id()),
                    function: FunctionId::new(function as u32),
                };
                let catch_value = self.materialize_catch_value(frame, target, pc, value, origin)?;
                frame.set_register(handler.catch_register.get(), catch_value);
                Ok(Flow::Goto(handler.handler.get() as usize))
            }
            None => Ok(Flow::Unwind(value, origin)),
        }
    }

    /// The shared catch-value decision: bytecode throws and supplied
    /// (non-`UNDEFINED`) values keep their identity; a still-lazy engine origin
    /// allocates the realm-intrinsic error object. The machine borrow is scoped
    /// so `error_at` never reborrows the `RefCell` while the mutable guard is
    /// live. `pc` is the faulting instruction: the reference driver passes its
    /// live pc; the linked postprocessor passes the frame-recorded pc.
    pub(super) fn materialize_catch_value(
        &self,
        frame: &NativeFrame<'_>,
        target: crate::RuntimeFunction,
        pc: usize,
        value: Value,
        origin: ThrowOrigin,
    ) -> Result<Value, RuntimeError> {
        if !crate::catch_value_needs_materialization(value, origin) {
            return Ok(value);
        }
        self.refresh_native_roots(frame);
        let materialized = {
            let mut machine = self.machine.borrow_mut();
            machine.materialize_engine_origin(origin)
        };
        materialized
            .map_err(|kind| self.error_at(target.module, kind, target.function.get() as usize, pc))
    }

    /// Handler-aware postprocessor for linked helper completions. Generated
    /// code routes an abnormal completion into a covering handler by copying
    /// the raw completion value into the catch register, so a caught, still-
    /// lazy engine throw must be materialized here, before the generated code
    /// sees it. A throw with no covering handler at the frame-recorded target
    /// and pc is returned untouched — pending metadata and all — so the
    /// uncaught path stays lazy.
    ///
    /// The pending throw is consumed before materialization, so a failed
    /// allocation cannot later be misread as a throw; the exact sourced error
    /// is stored in `pending_error` and surfaced as `FatalTrap`, bypassing
    /// JavaScript handlers. `pending_fatal_kind` is never used for this case.
    pub(super) fn finish_helper_result(
        &self,
        frame: &NativeFrame<'_>,
        result: HelperResult,
    ) -> HelperResult {
        if self.backend != Backend::Linked || result.tag != CompletionTag::Throw {
            return result;
        }
        let (target, pc) = {
            let activations = self.activations.borrow();
            match activations.last() {
                Some(activation) => (activation.target, frame.pc() as usize),
                None => return result,
            }
        };
        let handle = self.code_ref(target.module);
        let code = handle.code(target.module);
        let function = &code.functions()[target.function.get() as usize];
        if crate::innermost_handler(function, pc).is_none() {
            return result;
        }
        self.pending_fault.take();
        let (value, origin) = self.take_matching_throw(result.value);
        match self.materialize_catch_value(frame, target, pc, value, origin) {
            Ok(catch_value) => HelperResult::throw(catch_value),
            Err(error) => {
                self.pending_error.set(Some(error));
                HelperResult {
                    tag: CompletionTag::FatalTrap,
                    value: Value::UNDEFINED,
                }
            }
        }
    }

    // -- Callee invocation ---------------------------------------------------

    /// Invokes a callee value: a runtime closure re-enters native execution; a
    /// host function/foreign value routes to the host. Shared with the
    /// interpreter's classification via [`Machine::callee_kind`].
    pub(super) fn invoke_callee(
        &self,
        callee: Value,
        this: Value,
        args: &[Value],
        new_target: Value,
    ) -> InvokeOutcome {
        let mark = self.machine.borrow_mut().hold_temporaries(&[]);
        let outcome = self.invoke_callee_forwarding(callee, this, args, new_target);
        self.machine.borrow_mut().release_temporaries(mark);
        outcome
    }

    /// [`Self::invoke_callee`], which releases what this holds for a forward.
    pub(super) fn invoke_callee_forwarding(
        &self,
        callee: Value,
        this: Value,
        args: &[Value],
        new_target: Value,
    ) -> InvokeOutcome {
        let mut callee = callee;
        let mut this = this;
        let mut args = Cow::Borrowed(args);
        let mut new_target = new_target;
        loop {
            let kind = self.machine.borrow().callee_kind(callee);
            match kind {
                Ok(CalleeKind::Runtime {
                    target,
                    captures,
                    context,
                }) => {
                    return self.invoke_runtime(
                        target,
                        &captures,
                        context,
                        this,
                        new_target,
                        args.as_ref(),
                    );
                }
                Ok(CalleeKind::Proxy) => {
                    let outcome = crate::builtins::proxy::call(
                        &mut self.machine.borrow_mut(),
                        callee,
                        this,
                        args.as_ref(),
                    );
                    return self.eval_outcome(outcome);
                }
                Ok(CalleeKind::ProxyRevoker) => {
                    let outcome = crate::builtins::proxy::call_revoker(
                        &mut self.machine.borrow_mut(),
                        callee,
                    );
                    return self.eval_outcome(outcome);
                }
                Ok(CalleeKind::Builtin { id }) => {
                    let result = {
                        self.machine
                            .borrow_mut()
                            .call_builtin(id, this, args.as_ref(), false)
                    };
                    match result {
                        Ok(BuiltinOutcome::Value(value)) => {
                            return InvokeOutcome::Value(value);
                        }
                        Ok(BuiltinOutcome::Call {
                            callee: next,
                            this_value: next_this,
                            arguments: next_arguments,
                        }) => {
                            self.machine.borrow_mut().hold_forwarded_call(
                                next,
                                next_this,
                                &next_arguments,
                            );
                            callee = next;
                            this = next_this;
                            args = Cow::Owned(next_arguments);
                            new_target = Value::UNDEFINED;
                        }
                        Ok(BuiltinOutcome::GeneratorResume {
                            generator,
                            completion,
                        }) => {
                            return self.resume_generator(generator, completion);
                        }
                        Ok(BuiltinOutcome::AsyncGeneratorResume {
                            generator,
                            completion,
                        }) => {
                            let outcome = self
                                .machine
                                .borrow_mut()
                                .enqueue_async_generator_request(generator, completion);
                            return match outcome {
                                Ok(promise) => InvokeOutcome::Value(promise),
                                Err(failure) => self.failure_outcome(failure),
                            };
                        }
                        Err(EvalFailure::Throw(origin)) => {
                            return InvokeOutcome::Threw(Value::UNDEFINED, origin);
                        }
                        Err(EvalFailure::ThrowValue(value)) => {
                            return InvokeOutcome::Threw(value, ThrowOrigin::Bytecode);
                        }
                        Err(EvalFailure::ThrowValueOrigin { value, origin }) => {
                            return InvokeOutcome::Threw(value, origin);
                        }
                        Err(EvalFailure::Runtime(kind)) => {
                            self.pending_fatal_kind.set(Some(kind));
                            return InvokeOutcome::Fatal;
                        }
                    }
                }
                Ok(CalleeKind::Bound) => {
                    let bound = self.machine.borrow().flatten_bound(
                        callee,
                        this,
                        args.as_ref(),
                        Value::UNDEFINED,
                    );
                    match bound {
                        Ok(bound) => {
                            callee = bound.target;
                            if new_target == Value::UNDEFINED {
                                this = bound.this_value;
                            }
                            args = Cow::Owned(bound.arguments);
                        }
                        Err(kind) => {
                            self.pending_fatal_kind.set(Some(kind));
                            return InvokeOutcome::Fatal;
                        }
                    }
                }
                Ok(CalleeKind::NotCallable) => {
                    return InvokeOutcome::Threw(
                        Value::UNDEFINED,
                        ThrowOrigin::TypeError { operation: "call" },
                    );
                }
                Err(kind) => {
                    self.pending_fatal_kind.set(Some(kind));
                    return InvokeOutcome::Fatal;
                }
            }
        }
    }

    /// Re-enters a runtime function with the active recursion and register
    /// ceilings, dispatching to the reference driver or the linked entry table.
    /// A call past the guest stack throws in place of the activation.
    pub(super) fn invoke_runtime(
        &self,
        target: crate::RuntimeFunction,
        captures: &[Value],
        context: Option<Value>,
        this: Value,
        new_target: Value,
        args: &[Value],
    ) -> InvokeOutcome {
        if self.machine.borrow().stack_overflows() {
            return InvokeOutcome::Threw(Value::UNDEFINED, crate::STACK_OVERFLOW);
        }
        let index = target.function.get() as usize;
        let handle = self.code_ref(target.module);
        let flags = handle.code(target.module).functions()[index].flags();
        if flags.is_async || flags.is_generator {
            return self.start_suspendable(target, captures, context, this, new_target, args);
        }
        let previous = {
            let mut machine = self.machine.borrow_mut();
            std::mem::replace(&mut machine.context_global, context)
        };
        let outcome = if self.backend == Backend::Reference || self.is_dynamic_module(target.module)
        {
            match self.execute(
                target.module,
                index,
                this,
                new_target,
                args.to_vec(),
                captures,
            ) {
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
                    self.pending_error.set(Some(error));
                    InvokeOutcome::Fatal
                }
            }
        } else {
            self.invoke_linked(target, captures, this, new_target, args)
        };
        self.machine.borrow_mut().context_global = previous;
        outcome
    }

    /// The start of a generator or an async function. It stays out of the frame of
    /// [`Self::invoke_runtime`], which a recursion has on the stack once for each
    /// level.
    #[inline(never)]
    pub(super) fn start_suspendable(
        &self,
        target: crate::RuntimeFunction,
        captures: &[Value],
        context: Option<Value>,
        this: Value,
        new_target: Value,
        args: &[Value],
    ) -> InvokeOutcome {
        let handle = self.code_ref(target.module);
        let flags = handle.code(target.module).functions()[target.function.get() as usize].flags();
        if flags.is_async && flags.is_generator {
            // An async generator's prologue runs on the shared Machine, like
            // the rest of its body.
            let start = GeneratorStart {
                target,
                captures: captures.to_vec(),
                context,
                this_value: this,
                new_target,
                args: args.to_vec(),
            };
            let started = self.machine.borrow_mut().start_generator(start, flags);
            return match started {
                Ok(generator) => InvokeOutcome::Value(generator),
                Err(failure) => self.failure_outcome(failure),
            };
        }
        if flags.is_generator {
            let created = self.machine.borrow_mut().create_generator(GeneratorStart {
                target,
                captures: captures.to_vec(),
                context,
                this_value: this,
                new_target,
                args: args.to_vec(),
            });
            let generator = match created {
                Ok(generator) => generator,
                Err(kind) => {
                    self.pending_fatal_kind.set(Some(kind));
                    return InvokeOutcome::Fatal;
                }
            };
            if flags.binds_at_call {
                let completion = GeneratorCompletion::Normal(Value::UNDEFINED);
                match self.resume_generator(generator, completion) {
                    InvokeOutcome::Value(_) => {}
                    other => return other,
                }
            }
            return InvokeOutcome::Value(generator);
        }
        // Async calls route through the shared reference Machine state
        // machine, which drives the body on the interpreter to its first
        // await or completion and returns the implicit Promise. No
        // bytecode, codegen, or ABI change is involved.
        let outcome = crate::vm::generator_async::start_async_function(
            &mut self.machine.borrow_mut(),
            target,
            captures,
            context,
            this,
            new_target,
            args,
        );
        match outcome {
            Ok(promise) => InvokeOutcome::Value(promise),
            Err(failure) => self.failure_outcome(failure),
        }
    }

    pub(super) fn resume_generator(
        &self,
        generator: Value,
        completion: GeneratorCompletion,
    ) -> InvokeOutcome {
        if self.machine.borrow().stack_overflows() {
            return InvokeOutcome::Threw(Value::UNDEFINED, crate::STACK_OVERFLOW);
        }
        let operation = crate::vm::generator_async::prepare_generator_operation(
            &mut self.machine.borrow_mut(),
            generator,
            completion,
        );
        let resumed = match operation {
            Ok(crate::vm::generator_async::PreparedGeneratorOperation::Start { start, .. }) => {
                if self.backend == Backend::Reference || self.is_dynamic_module(start.target.module)
                {
                    self.start_reference_generator(start)
                } else {
                    self.start_linked_generator(start)
                }
            }
            Ok(crate::vm::generator_async::PreparedGeneratorOperation::Resume {
                activation,
                completion,
            }) => {
                if self.backend == Backend::Reference
                    || self.is_dynamic_module(activation.target.module)
                {
                    self.resume_reference_generator(activation, completion)
                } else {
                    self.resume_linked_generator(activation, completion)
                }
            }
            Ok(crate::vm::generator_async::PreparedGeneratorOperation::Complete(value)) => {
                return self.generator_result(value, true);
            }
            Ok(crate::vm::generator_async::PreparedGeneratorOperation::Raise { value, origin }) => {
                return InvokeOutcome::Threw(value, origin);
            }
            Err(failure) => return self.failure_outcome(failure),
        };

        match resumed {
            Some(GeneratorResume::Yield { value, activation }) => {
                let result = self
                    .machine
                    .borrow_mut()
                    .settle_generator_yield(generator, value, activation);
                self.eval_outcome(result)
            }
            Some(GeneratorResume::Return(value)) => {
                let settled = self
                    .machine
                    .borrow_mut()
                    .settle_generator_completed(generator);
                if let Err(failure) = settled {
                    return self.failure_outcome(failure);
                }
                self.generator_result(value, true)
            }
            Some(GeneratorResume::Throw { value, origin }) => {
                let settled = self
                    .machine
                    .borrow_mut()
                    .settle_generator_completed(generator);
                if let Err(failure) = settled {
                    return self.failure_outcome(failure);
                }
                InvokeOutcome::Threw(value, origin)
            }
            None => {
                if let Err(failure) = self
                    .machine
                    .borrow_mut()
                    .settle_generator_completed(generator)
                {
                    return self.failure_outcome(failure);
                }
                InvokeOutcome::Fatal
            }
        }
    }

    pub(super) fn generator_result(&self, value: Value, done: bool) -> InvokeOutcome {
        let result = self.machine.borrow_mut().iterator_result(value, done);
        self.eval_outcome(result)
    }

    pub(super) fn eval_outcome(&self, result: Result<Value, EvalFailure>) -> InvokeOutcome {
        match result {
            Ok(value) => InvokeOutcome::Value(value),
            Err(failure) => self.failure_outcome(failure),
        }
    }

    pub(super) fn failure_outcome(&self, failure: EvalFailure) -> InvokeOutcome {
        match failure {
            EvalFailure::Throw(origin) => InvokeOutcome::Threw(Value::UNDEFINED, origin),
            EvalFailure::ThrowValue(value) => InvokeOutcome::Threw(value, ThrowOrigin::Bytecode),
            EvalFailure::ThrowValueOrigin { value, origin } => InvokeOutcome::Threw(value, origin),
            EvalFailure::Runtime(kind) => {
                self.pending_fatal_kind.set(Some(kind));
                InvokeOutcome::Fatal
            }
        }
    }

    pub(super) fn get_outcome(
        &self,
        outcome: Result<GetOutcome, EvalFailure>,
        receiver: Value,
    ) -> InvokeOutcome {
        match outcome {
            Ok(GetOutcome::Value(value)) => InvokeOutcome::Value(value),
            Ok(GetOutcome::Text(text)) => {
                match self.machine.borrow_mut().allocate(HeapEntry::String(text)) {
                    Ok(value) => InvokeOutcome::Value(value),
                    Err(kind) => {
                        self.pending_fatal_kind.set(Some(kind));
                        InvokeOutcome::Fatal
                    }
                }
            }
            Ok(GetOutcome::Getter(getter)) => {
                self.invoke_callee(getter, receiver, &[], Value::UNDEFINED)
            }
            Err(failure) => self.failure_outcome(failure),
        }
    }

    pub(super) fn get_ascii(&self, object: Value, name: &str) -> InvokeOutcome {
        let key = crate::PropertyKey::Named(self.machine.borrow_mut().intern_str(name));
        let outcome = self
            .machine
            .borrow_mut()
            .internal_get(object, &key, object)
            .map(crate::GetOutcome::Value);
        self.get_outcome(outcome, object)
    }
}
