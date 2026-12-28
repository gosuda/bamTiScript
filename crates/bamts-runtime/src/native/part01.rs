use super::*;

impl<'m, 'h, H: Host> NativeEngine<'m, 'h, H> {
    pub(super) fn build(
        program: &'m Program<Verified>,
        entries: &'m dyn NativeEntryTable,
        host: &'h mut H,
        limits: Limits,
        backend: Backend,
        cancel: bamts_cancel::CancellationToken,
    ) -> Self
    where
        'm: 'h,
    {
        Self::build_with_tiering(program, entries, host, limits, backend, cancel, None)
    }

    pub(super) fn build_with_tiering(
        program: &'m Program<Verified>,
        entries: &'m dyn NativeEntryTable,
        host: &'h mut H,
        limits: Limits,
        backend: Backend,
        cancel: bamts_cancel::CancellationToken,
        tiering: Option<TieringTable>,
    ) -> Self
    where
        'm: 'h,
    {
        let mut machine = Machine::new_with_cancel(program, host, limits, cancel.clone());
        machine.frames.clear();
        machine.live_registers = 0;
        NativeEngine {
            machine: RefCell::new(machine),
            program,
            entries,
            backend,
            activations: RefCell::new(Vec::new()),
            stdout: RefCell::new(Vec::new()),
            exit_code: Cell::new(0),
            pending_throw: Cell::new(None),
            pending_fault: Cell::new(None),
            pending_fatal_kind: Cell::new(None),
            pending_error: Cell::new(None),
            pending_abi_error: Cell::new(None),
            cancel,
            tiering: tiering.map(RefCell::new),
        }
    }

    /// A native engine that drives control flow itself (the compiler-free
    /// reference backend). `entries` is used only for nested calls under the
    /// linked backend; the reference backend recurses internally.
    #[must_use]
    pub fn new(
        program: &'m Program<Verified>,
        entries: &'m dyn NativeEntryTable,
        host: &'h mut H,
        limits: Limits,
    ) -> Self
    where
        'm: 'h,
    {
        Self::build(
            program,
            entries,
            host,
            limits,
            Backend::Reference,
            bamts_cancel::CancellationToken::new(),
        )
    }

    /// Buffered process stdout produced during execution.
    #[must_use]
    pub fn stdout(&self) -> Vec<u8> {
        self.stdout.borrow().clone()
    }

    /// The process exit code.
    #[must_use]
    pub fn exit_code(&self) -> i32 {
        self.exit_code.get()
    }

    pub(super) fn max_call_depth(&self) -> usize {
        self.machine.borrow().limits.max_call_depth
    }

    pub(super) fn max_total_registers(&self) -> usize {
        self.machine.borrow().limits.max_total_registers
    }

    pub(super) fn uncaught_throw_at(
        &self,
        module: ModuleId,
        function: usize,
        pc: usize,
        value: Value,
        origin: ThrowOrigin,
    ) -> RuntimeError {
        if let Some((site, fault_pc)) = self.pending_fault.take() {
            return self.error_at(
                site.module,
                RuntimeErrorKind::UncaughtThrow {
                    value,
                    origin,
                    constructor_name: None,
                    message: None,
                },
                site.function.get() as usize,
                fault_pc,
            );
        }
        self.error_at(
            module,
            RuntimeErrorKind::UncaughtThrow {
                value,
                origin,
                constructor_name: None,
                message: None,
            },
            function,
            pc,
        )
    }

    pub(super) fn error_at(
        &self,
        module: ModuleId,
        kind: RuntimeErrorKind,
        function: usize,
        pc: usize,
    ) -> RuntimeError {
        self.machine
            .borrow()
            .error_at_in_module(kind, module, function, pc)
    }

    pub(super) fn module(&self, module: ModuleId) -> &Module<Verified> {
        debug_assert!((module.get() as usize) < self.machine.borrow().dynamic_base);
        &self
            .program
            .module(module)
            .expect("verified native module id remains in bounds")
            .code
    }

    pub(super) fn code_ref(&self, module: ModuleId) -> CodeRef<'m> {
        let dynamic = {
            let machine = self.machine.borrow();
            let index = module.get() as usize;
            (index >= machine.dynamic_base).then(|| {
                machine.dynamic[index - machine.dynamic_base]
                    .program
                    .clone()
            })
        };
        dynamic.map_or(CodeRef::Root(self.program), CodeRef::Dynamic)
    }

    pub(super) fn is_dynamic_module(&self, module: ModuleId) -> bool {
        module.get() as usize >= self.machine.borrow().dynamic_base
    }

    /// Appends the root set of the current native activation to `roots`. The
    /// registers are driver-stack locals, so they must be copied into the Machine
    /// before GC.
    pub(super) fn extend_with_native_roots(&self, registers: &[Value], roots: &mut Vec<Value>) {
        let activations = self.activations.borrow();
        let activation = activations
            .last()
            .expect("a native root snapshot requires an active activation");
        roots.reserve(
            registers.len()
                + activation.args.len()
                + 2
                + usize::from(activation.arguments_object.is_some())
                + usize::from(activation.pending_resume.is_some())
                + usize::from(self.pending_throw.get().is_some()),
        );
        roots.extend_from_slice(registers);
        roots.push(activation.this_value);
        roots.push(activation.new_target);
        roots.extend_from_slice(&activation.args);
        roots.extend(activation.arguments_object);
        roots.extend(
            activation
                .pending_resume
                .map(|completion| completion.value()),
        );
        roots.extend(self.pending_throw.get().map(|pending| pending.value));
    }

    pub(super) fn push_native_roots(&self, registers: &[Value]) {
        let depth = self.activations.borrow().len() - 1;
        let mut roots = Vec::new();
        self.extend_with_native_roots(registers, &mut roots);
        self.machine.borrow_mut().push_native_roots(depth, &roots);
    }

    /// Rebuilds the activation's roots inside the vector the Machine already
    /// holds, so a helper call allocates nothing for them.
    pub(super) fn refresh_native_roots(&self, frame: &NativeFrame<'_>) {
        let depth = self.activations.borrow().len() - 1;
        self.machine
            .borrow_mut()
            .refresh_native_roots_with(depth, |roots| {
                self.extend_with_native_roots(frame.registers(), roots);
            });
    }

    pub(super) fn pop_native_roots(&self) {
        let depth = self.activations.borrow().len() - 1;
        self.machine.borrow_mut().pop_native_roots(depth);
    }

    /// The only re-entrant native-helper boundary. Refresh first because the
    /// helper may collect before it decodes operands or enters another engine.
    pub(super) fn prepare_native_helper(&self, frame: &NativeFrame<'_>) {
        self.refresh_native_roots(frame);
        let mut machine = self.machine.borrow_mut();
        if machine.gc_pending() {
            machine.collect_if_pending();
        }
    }

    // -- Reference backend: control-flow driver ------------------------------

    /// Executes the program entry with the reference driver, then drives the
    /// shared automatic event loop to quiescence. Never invokes [`Machine::run`];
    /// it reuses the machine's own loop driver directly.
    pub fn run(self) -> Result<Execution, RuntimeError> {
        let result: Result<Execution, RuntimeError> = (|| {
            self.machine.borrow_mut().instantiate_modules()?;
            let entry = self.program.entry();
            let mut execution = if self.machine.borrow().module_graph_suspends(entry) {
                self.machine
                    .borrow_mut()
                    .evaluate_instantiated_module(entry)?
            } else {
                self.evaluate_reference_module(entry)?.ok_or_else(|| {
                    let function = self.module(entry).entry().get() as usize;
                    self.error_at(
                        entry,
                        RuntimeErrorKind::InvalidVerifiedProgram {
                            module: entry,
                            instruction: Instruction::Halt,
                        },
                        function,
                        0,
                    )
                })?
            };
            if self.machine.borrow().exiting {
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                execution.outcome.exit_code = self
                    .machine
                    .borrow()
                    .exiting_exit_code(execution.outcome.exit_code);
            } else {
                self.machine.borrow_mut().run_to_quiescence()?;
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                execution.outcome.exit_code = self
                    .machine
                    .borrow()
                    .effective_exit_code(execution.outcome.exit_code);
            }
            Ok(execution)
        })();
        self.machine.borrow_mut().clear_kept_alive_for_job();
        match result {
            Ok(execution) => Ok(execution),
            Err(error)
                if self.machine.borrow().exiting
                    && matches!(error.kind, RuntimeErrorKind::Cancelled) =>
            {
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                let exit_code = self
                    .machine
                    .borrow()
                    .exiting_exit_code(self.exit_code.get());
                Ok(Execution {
                    outcome: ExecutionOutcome {
                        stdout: self.stdout.borrow().clone(),
                        exit_code,
                    },
                    value: Value::UNDEFINED,
                    link: Value::UNDEFINED,
                    entry_registers: Vec::new(),
                })
            }
            Err(mut error) => {
                self.machine.borrow_mut().enrich_uncaught_throw(&mut error);
                self.machine.borrow_mut().cancel_pending_timers_on_exit();
                Err(error)
            }
        }
    }

    pub(super) fn evaluate_reference_module(
        &self,
        module: ModuleId,
    ) -> Result<Option<Execution>, RuntimeError> {
        let dependencies = match self.machine.borrow_mut().begin_module_evaluation(module)? {
            crate::ModuleEvaluation::Cycle => return Ok(None),
            crate::ModuleEvaluation::Evaluated(result) => return result.map(|()| None),
            crate::ModuleEvaluation::Ready(dependencies) => dependencies,
        };
        for dependency in dependencies {
            if let Err(error) = self.evaluate_reference_module(dependency) {
                return self
                    .machine
                    .borrow_mut()
                    .finish_module_evaluation(module, Err(error))
                    .map(Some);
            }
        }

        let code = self.module(module);
        let function = code.entry().get() as usize;
        let register_count = code.functions()[function].register_count() as usize;
        let result = if self.max_call_depth() < 1 {
            Err(self.error_at(
                module,
                RuntimeErrorKind::CallDepthExceeded {
                    limit: self.max_call_depth(),
                },
                function,
                0,
            ))
        } else if register_count > self.max_total_registers() {
            Err(self.error_at(
                module,
                RuntimeErrorKind::RegisterLimitExceeded {
                    limit: self.max_total_registers(),
                },
                function,
                0,
            ))
        } else {
            self.execute(
                module,
                function,
                Value::UNDEFINED,
                Value::UNDEFINED,
                Vec::new(),
                &[],
            )
            .and_then(|(completion, registers)| match completion {
                FrameCompletion::Normal(value) => Ok(Execution {
                    outcome: ExecutionOutcome {
                        stdout: self.stdout.borrow().clone(),
                        exit_code: self.exit_code.get(),
                    },
                    value,
                    link: value,
                    entry_registers: registers,
                }),
                FrameCompletion::Unwind(value, origin, pc) => {
                    Err(self.uncaught_throw_at(module, function, pc, value, origin))
                }
                FrameCompletion::Suspend(value, _) => Err(self.error_at(
                    module,
                    RuntimeErrorKind::InvalidValue { value },
                    function,
                    0,
                )),
            })
        };
        self.machine
            .borrow_mut()
            .finish_module_evaluation(module, result)
            .map(Some)
    }

    /// Seeds a fresh register file: leading captures, then parameters, the rest
    /// uninitialized — identical to the interpreter's frame prologue.
    pub(super) fn seed_registers(
        &self,
        code: &Module<Verified>,
        function: usize,
        captures: &[Value],
        args: &[Value],
    ) -> Vec<Value> {
        let metadata = &code.functions()[function];
        let register_count = metadata.register_count() as usize;
        let capture_count = metadata.capture_count() as usize;
        let parameter_count = metadata.parameter_count() as usize;
        let mut registers = vec![Value::UNINITIALIZED; register_count];
        for index in 0..capture_count {
            if let Some(slot) = registers.get_mut(index) {
                *slot = captures.get(index).copied().unwrap_or(Value::UNDEFINED);
            }
        }
        for index in 0..parameter_count {
            if let Some(slot) = registers.get_mut(capture_count + index) {
                *slot = args.get(index).copied().unwrap_or(Value::UNDEFINED);
            }
        }
        registers
    }

    /// Drives one activation to termination. Pushes the activation metadata,
    /// runs the instruction loop over a driver-local register file, and returns
    /// both the completion and the final register file (the caller ignores the
    /// registers except for the entry frame).
    pub(super) fn execute(
        &self,
        module: ModuleId,
        function: usize,
        this_value: Value,
        new_target: Value,
        args: Vec<Value>,
        captures: &[Value],
    ) -> Result<(FrameCompletion, Vec<Value>), RuntimeError> {
        let handle = self.code_ref(module);
        let code = handle.code(module);
        let register_count = code.functions()[function].register_count() as usize;
        let mut registers = self.seed_registers(code, function, captures, &args);
        let reserved = self
            .machine
            .borrow_mut()
            .reserve_native_activation(register_count);
        reserved.map_err(|kind| self.error_at(module, kind, function, 0))?;
        self.activations.borrow_mut().push(Activation {
            this_value,
            new_target,
            args,
            arguments_object: None,
            pending_resume: None,
            target: crate::RuntimeFunction {
                module,
                function: FunctionId::new(function as u32),
            },
        });
        self.push_native_roots(&registers);
        let completion =
            self.run_frame(module, function, code, &mut registers, FrameDrive::Ordinary);
        self.pop_native_roots();
        self.activations.borrow_mut().pop();
        self.machine
            .borrow_mut()
            .release_native_activation(register_count);
        completion.map(|completion| (completion, registers))
    }

    /// The instruction loop for one activation. `registers` is the caller-owned
    /// register file; a [`NativeFrame`] borrows it disjointly from `self`.
    pub(super) fn run_frame(
        &self,
        module: ModuleId,
        function: usize,
        code: &Module<Verified>,
        registers: &mut Vec<Value>,
        drive: FrameDrive,
    ) -> Result<FrameCompletion, RuntimeError> {
        let length = u16::try_from(registers.len()).map_err(|_| {
            let limit = self.max_total_registers();
            self.error_at(
                module,
                RuntimeErrorKind::RegisterLimitExceeded { limit },
                function,
                0,
            )
        })?;
        let handles = registers.as_mut_ptr();
        let mut shadow = ShadowFrame::new(std::ptr::null_mut(), 0, module.get(), handles, length);
        let mut frame =
            NativeFrame::new(&mut shadow, registers.as_mut_slice()).ok_or_else(|| {
                self.error_at(
                    module,
                    RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    },
                    function,
                    0,
                )
            })?;

        let target = crate::RuntimeFunction {
            module,
            function: FunctionId::new(function as u32),
        };
        let mut pc = match drive {
            FrameDrive::Ordinary | FrameDrive::GeneratorStart => 0,
            FrameDrive::Resume { pc: resume_pc } => {
                let length = code.functions()[function].code().len();
                if resume_pc >= length {
                    return Err(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        },
                        function,
                        resume_pc,
                    ));
                }
                resume_pc
            }
            FrameDrive::GeneratorResume { token, completion } => {
                let suspend_pc = token.checked_sub(1).map(|pc| pc as usize).ok_or_else(|| {
                    self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        },
                        function,
                        0,
                    )
                })?;
                let Instruction::Suspend {
                    dst, resume, mode, ..
                } = code.functions()[function].code()[suspend_pc]
                else {
                    return Err(self.error_at(
                        module,
                        RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        },
                        function,
                        suspend_pc,
                    ));
                };
                frame.set_register(dst.get(), completion.value());
                frame.set_register(mode.get(), Value::int32(completion.mode()));
                resume.get() as usize
            }
        };
        loop {
            let instruction = code.functions()[function].code()[pc];
            if is_inline_instruction(instruction) {
                let consumed = self.machine.borrow_mut().consume_fuel(1);
                if let Err(kind) = consumed {
                    return Err(self.error_at(module, kind, function, pc));
                }
            }

            // Control-flow opcodes are the driver's own responsibility (the CLIF
            // the AOT/JIT backend generates); every value/heap/host opcode is
            // routed through `dispatch` into the shared semantics.
            match instruction {
                Instruction::Move { dst, src } => {
                    let value = frame.register(src.get());
                    frame.set_register(dst.get(), value);
                    pc += 1;
                }
                Instruction::Jump { target } => {
                    let next = target.get() as usize;
                    let function_id = FunctionId::new(function as u32);
                    if let Some(entry) = self.poll_osr_entry(module, function_id, next, pc) {
                        let osr_pc = entry.pc.get();
                        // End the NativeFrame borrow of `shadow` before transfer_osr.
                        {
                            let _frame = frame;
                        }
                        match self.transfer_osr(module, function, &mut shadow, osr_pc)? {
                            OsrFlow::Done(completion) => return Ok(completion),
                            OsrFlow::ContinueAt(resume_pc) => {
                                frame = NativeFrame::new(&mut shadow, registers.as_mut_slice())
                                    .ok_or_else(|| {
                                        self.error_at(
                                            module,
                                            RuntimeErrorKind::InvalidValue {
                                                value: Value::UNDEFINED,
                                            },
                                            function,
                                            resume_pc,
                                        )
                                    })?;
                                pc = resume_pc;
                            }
                        }
                    } else {
                        pc = next;
                    }
                }
                Instruction::JumpIfTrue { condition, target } => {
                    let value = frame.register(condition.get());
                    if self.truthy(&mut frame, value) {
                        let next = target.get() as usize;
                        let function_id = FunctionId::new(function as u32);
                        if let Some(entry) = self.poll_osr_entry(module, function_id, next, pc) {
                            let osr_pc = entry.pc.get();
                            // End the NativeFrame borrow of `shadow` before transfer_osr.
                            {
                                let _frame = frame;
                            }
                            match self.transfer_osr(module, function, &mut shadow, osr_pc)? {
                                OsrFlow::Done(completion) => return Ok(completion),
                                OsrFlow::ContinueAt(resume_pc) => {
                                    frame = NativeFrame::new(&mut shadow, registers.as_mut_slice())
                                        .ok_or_else(|| {
                                            self.error_at(
                                                module,
                                                RuntimeErrorKind::InvalidValue {
                                                    value: Value::UNDEFINED,
                                                },
                                                function,
                                                resume_pc,
                                            )
                                        })?;
                                    pc = resume_pc;
                                }
                            }
                        } else {
                            pc = next;
                        }
                    } else {
                        pc += 1;
                    }
                }
                Instruction::JumpIfFalse { condition, target } => {
                    let value = frame.register(condition.get());
                    if self.truthy(&mut frame, value) {
                        pc += 1;
                    } else {
                        let next = target.get() as usize;
                        let function_id = FunctionId::new(function as u32);
                        if let Some(entry) = self.poll_osr_entry(module, function_id, next, pc) {
                            let osr_pc = entry.pc.get();
                            // End the NativeFrame borrow of `shadow` before transfer_osr.
                            {
                                let _frame = frame;
                            }
                            match self.transfer_osr(module, function, &mut shadow, osr_pc)? {
                                OsrFlow::Done(completion) => return Ok(completion),
                                OsrFlow::ContinueAt(resume_pc) => {
                                    frame = NativeFrame::new(&mut shadow, registers.as_mut_slice())
                                        .ok_or_else(|| {
                                            self.error_at(
                                                module,
                                                RuntimeErrorKind::InvalidValue {
                                                    value: Value::UNDEFINED,
                                                },
                                                function,
                                                resume_pc,
                                            )
                                        })?;
                                    pc = resume_pc;
                                }
                            }
                        } else {
                            pc = next;
                        }
                    }
                }
                Instruction::Return { value } => {
                    return Ok(FrameCompletion::Normal(frame.register(value.get())));
                }
                Instruction::Halt => return Ok(FrameCompletion::Normal(Value::UNDEFINED)),
                Instruction::Throw { value } => {
                    let thrown = frame.register(value.get());
                    match self.raise(
                        &mut frame,
                        code,
                        function,
                        pc,
                        thrown,
                        ThrowOrigin::Bytecode,
                    )? {
                        Flow::Next => pc += 1,
                        Flow::Goto(target) => pc = target,
                        Flow::Unwind(value, origin) => {
                            return Ok(FrameCompletion::Unwind(value, origin, pc));
                        }
                    }
                }
                Instruction::Suspend { src, .. }
                    if matches!(
                        drive,
                        FrameDrive::GeneratorStart | FrameDrive::GeneratorResume { .. }
                    ) =>
                {
                    let token = u32::try_from(pc + 1).map_err(|_| {
                        self.error_at(
                            module,
                            RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            },
                            function,
                            pc,
                        )
                    })?;
                    return Ok(FrameCompletion::Suspend(frame.register(src.get()), token));
                }
                instruction @ (Instruction::Suspend { .. } | Instruction::Await { .. }) => {
                    let operation = match instruction {
                        Instruction::Suspend { .. } => "suspend outside an engine-owned event loop",
                        Instruction::Await { .. } => "await outside an engine-owned event loop",
                        _ => unreachable!(),
                    };
                    match self.raise(
                        &mut frame,
                        code,
                        function,
                        pc,
                        Value::UNDEFINED,
                        ThrowOrigin::TypeError { operation },
                    )? {
                        Flow::Next => pc += 1,
                        Flow::Goto(target) => pc = target,
                        Flow::Unwind(value, origin) => {
                            return Ok(FrameCompletion::Unwind(value, origin, pc));
                        }
                    }
                }
                other => {
                    frame.set_resume(pc as u32);
                    let (call, dst) = self.lower(other, &frame, pc);
                    let result = self.dispatch(&mut frame, call);
                    match self.apply(&mut frame, target, code, pc, dst, result)? {
                        Flow::Next => pc += 1,
                        Flow::Goto(target) => pc = target,
                        Flow::Unwind(value, origin) => {
                            return Ok(FrameCompletion::Unwind(value, origin, pc));
                        }
                    }
                }
            }
        }
    }
}
