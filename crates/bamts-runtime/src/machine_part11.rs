use super::*;

impl<'a, H: Host> Machine<'a, H> {
    /// Runs one async step and settles it. The result Promise, the activation
    /// record and the step's value live in Rust locals across code that can
    /// collect, so they stay rooted until the step is settled.
    pub(super) fn drive_and_settle_async(
        &mut self,
        record: Value,
        promise: Value,
        stop_depth: usize,
        inject: Option<(Value, ThrowOrigin, usize)>,
    ) -> Result<(), EvalFailure> {
        self.with_native_roots(&[record, promise], |machine| {
            let step = machine.drive_async_activation(stop_depth, inject);
            machine.settle_async_step_keeping_value(record, promise, step)
        })
    }

    pub(super) fn settle_async_step_rooted(
        &mut self,
        record: Value,
        promise: Value,
        step: Result<AsyncStep, EvalFailure>,
    ) -> Result<(), EvalFailure> {
        self.with_native_roots(&[record, promise], |machine| {
            machine.settle_async_step_keeping_value(record, promise, step)
        })
    }

    /// Settles inside the innermost native root frame, adding the step's value
    /// to it first.
    pub(super) fn settle_async_step_keeping_value(
        &mut self,
        record: Value,
        promise: Value,
        step: Result<AsyncStep, EvalFailure>,
    ) -> Result<(), EvalFailure> {
        if let Some(value) = step.as_ref().ok().and_then(AsyncStep::held_value) {
            self.native_roots
                .last_mut()
                .expect("the caller pushed a native root frame")
                .push(value);
        }
        self.settle_async_step(record, promise, step)
    }

    /// Resumes a suspended async activation inside its Promise reaction job. On
    /// fulfillment the awaited value is written to `Suspend.dst`; on rejection
    /// the reason is thrown at the `Suspend` pc so a covering `try`/`catch`
    /// runs. The activation is one-shot; a second resume is a hard error.
    pub(super) fn resume_async(
        &mut self,
        record: Value,
        value: Value,
        rejection: Option<ThrowOrigin>,
    ) -> Result<(), RuntimeErrorKind> {
        let promise = self.async_activation_promise(record)?;
        let module_entry = self.async_activation_module(record)?.is_some();
        let activation = self.take_async_activation(record)?;
        let register_count = activation.registers.len();
        if self.call_depth_exhausted() {
            self.release_suspended_activation_registers(register_count);
            return Err(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            });
        }
        let suspend_pc = activation
            .resume_token
            .checked_sub(1)
            .expect("suspended async token is nonzero") as usize;
        let instruction = self.module_code(activation.target.module).functions()
            [activation.target.function.get() as usize]
            .code()[suspend_pc];
        let (Instruction::Suspend { dst, resume, .. } | Instruction::Await { dst, resume, .. }) =
            instruction
        else {
            unreachable!("async resume token names a suspension instruction");
        };
        let stop_depth = self.frames.len();
        let return_to = if module_entry {
            None
        } else {
            self.frames.last().map(|frame| ReturnTo {
                destination: None,
                call_pc: frame.pc,
                constructed: None,
            })
        };
        let mut frame = Frame {
            module: activation.target.module,
            function: activation.target.function.get() as usize,
            pc: resume.get() as usize,
            registers: activation.registers,
            return_to,
            this_value: activation.this_value,
            new_target: activation.new_target,
            args: activation.args,
            arguments_object: activation.arguments_object,
            context: activation.context,
            outer_context: None,
        };
        let inject = match rejection {
            None => {
                frame.registers[dst.get() as usize] = value;
                None
            }
            Some(origin) => Some((value, origin, suspend_pc)),
        };
        frame.outer_context = std::mem::replace(&mut self.context_global, frame.context);
        self.frames.push(frame);
        match self.drive_and_settle_async(record, promise, stop_depth, inject) {
            Ok(()) => Ok(()),
            Err(EvalFailure::Runtime(kind)) => {
                // A fatal failure during a module entry's resume leaves the
                // module retryable instead of stuck in flight.
                if let Ok(Some(module)) = self.async_activation_module(record) {
                    self.abort_module_evaluation(module);
                }
                Err(kind)
            }
            Err(_) => Err(RuntimeErrorKind::InvalidValue { value: record }),
        }
    }

    /// Runs the interpreter loop for a detached async activation under one
    /// suspend and one unwind boundary, optionally injecting a rejection at the
    /// resumed `Suspend` pc first. It reports the awaited value on suspension,
    /// the returned value on completion, or an uncaught throw; runtime limit
    /// failures propagate as fatal `EvalFailure::Runtime`.
    pub(super) fn drive_async_activation(
        &mut self,
        stop_depth: usize,
        inject: Option<(Value, ThrowOrigin, usize)>,
    ) -> Result<AsyncStep, EvalFailure> {
        self.last_completion = None;
        self.pending_async_suspend = None;
        self.callback_boundaries.push(stop_depth);
        self.async_boundaries.push(stop_depth);
        let result = match inject {
            None => self.run_loop(stop_depth),
            Some((value, origin, faulting_pc)) => match self.throw(value, origin, faulting_pc) {
                Ok(()) => self.run_loop(stop_depth),
                Err(error) => Err(error),
            },
        };
        self.async_boundaries
            .pop()
            .expect("async execution owns its suspend boundary");
        self.callback_boundaries
            .pop()
            .expect("async execution owns its unwind boundary");
        match result {
            Ok(Some(execution)) => Ok(AsyncStep::Return {
                value: execution.value,
                execution: Some(execution),
            }),
            Ok(None) => {
                if let Some((awaited, activation)) = self.pending_async_suspend.take() {
                    Ok(AsyncStep::Suspend {
                        awaited,
                        activation,
                    })
                } else {
                    Ok(AsyncStep::Return {
                        value: self.last_completion.take().unwrap_or(Value::UNDEFINED),
                        execution: None,
                    })
                }
            }
            Err(error) => {
                self.unwind_frames_to(stop_depth);
                match &error.kind {
                    RuntimeErrorKind::UncaughtThrow { .. } => Ok(AsyncStep::Throw(error)),
                    _ => Err(EvalFailure::Runtime(error.kind)),
                }
            }
        }
    }

    /// Settles the result Promise (or arms the next await) for one async step.
    pub(super) fn settle_async_step(
        &mut self,
        record: Value,
        promise: Value,
        step: Result<AsyncStep, EvalFailure>,
    ) -> Result<(), EvalFailure> {
        match step {
            Ok(AsyncStep::Suspend {
                awaited,
                activation,
            }) => {
                let register_count = activation.registers.len();
                let result = self
                    .store_async_activation(record, activation)
                    .and_then(|()| self.await_promise(awaited, record));
                if result.is_err() {
                    let released = self
                        .take_async_activation(record)
                        .map_or(register_count, |stored| stored.registers.len());
                    self.release_suspended_activation_registers(released);
                }
                result
            }
            Ok(AsyncStep::Return { value, execution }) => {
                self.store_async_module_completion(record, execution.map(Ok))?;
                let module = self
                    .async_activation_module(record)
                    .map_err(EvalFailure::Runtime)?;
                let Some(module) = module else {
                    return self
                        .resolve_promise(promise, value)
                        .map_err(EvalFailure::Runtime);
                };
                // Module terminal settlement: the shared evaluation Promise
                // fulfills with the namespace (so every in-flight dynamic
                // importer unwraps it through `await`), and the module state
                // stores the success — exactly once, before any reaction
                // observing the settlement can run.
                let namespace = self
                    .module_namespace(module, module)
                    .map_err(|error| EvalFailure::Runtime(error.kind))?;
                self.fulfill_promise(promise, namespace)
                    .map_err(EvalFailure::Runtime)?;
                self.settle_module_evaluation(module, Ok(()));
                Ok(())
            }
            Ok(AsyncStep::Throw(error)) => {
                let RuntimeErrorKind::UncaughtThrow { value, origin, .. } = error.kind.clone()
                else {
                    unreachable!("async throws retain an uncaught-throw error");
                };
                self.store_async_module_completion(record, Some(Err(error.clone())))?;
                let module = self
                    .async_activation_module(record)
                    .map_err(EvalFailure::Runtime)?;
                if let Some(module) = module {
                    // The identical uncaught throw is cached as the module's
                    // stored failure and rejects the shared evaluation
                    // Promise once.
                    self.settle_module_evaluation(module, Err(error));
                }
                // Normalize through promise_rejection_value: engine-origin
                // Throw(origin) materializes once; ThrowValue /
                // ThrowValueOrigin keep their supplied values.
                let failure = if catch_value_needs_materialization(value, origin) {
                    EvalFailure::Throw(origin)
                } else if matches!(origin, ThrowOrigin::Bytecode) {
                    EvalFailure::ThrowValue(value)
                } else {
                    EvalFailure::ThrowValueOrigin { value, origin }
                };
                self.reject_promise_failure(promise, failure)
            }
            Err(failure) => Err(failure),
        }
    }

    /// Creates a lazy `async function*` object. Calling the function runs no
    /// body code; the first `.next()` starts the activation.
    pub(crate) fn create_async_generator(
        &mut self,
        start: GeneratorStart,
    ) -> Result<Value, RuntimeErrorKind> {
        self.allocate(HeapEntry::AsyncGenerator {
            state: AsyncGeneratorState::SuspendedStart(start),
            queue: VecDeque::new(),
            properties: PropertyMap::default(),
            prototype: Some(self.intrinsics.builtins.async_generator_prototype()),
            extensible: true,
        })
    }

    /// `%AsyncGeneratorPrototype%.next`: never throws synchronously. An
    /// incompatible receiver rejects the returned Promise; otherwise the
    /// request joins the FIFO and the front request drives the body when the
    /// generator is idle.
    pub(crate) fn enqueue_async_generator_request(
        &mut self,
        generator: Value,
        completion: GeneratorCompletion,
    ) -> Result<Value, EvalFailure> {
        if self.stack_overflows() {
            return Err(EvalFailure::Throw(STACK_OVERFLOW));
        }
        let capability = self.create_promise()?;
        let operation = completion.operation().async_receiver_error();
        let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)? else {
            self.reject_promise(
                capability,
                Value::UNDEFINED,
                ThrowOrigin::TypeError { operation },
            )
            .map_err(EvalFailure::Runtime)?;
            return Ok(capability);
        };
        let HeapEntry::AsyncGenerator { state, queue, .. } = &mut self.heap[index] else {
            self.reject_promise(
                capability,
                Value::UNDEFINED,
                ThrowOrigin::TypeError { operation },
            )
            .map_err(EvalFailure::Runtime)?;
            return Ok(capability);
        };
        queue.push_back(AsyncGeneratorRequest {
            completion,
            capability,
        });
        let should_drive = !matches!(
            crate::vm::async_iterators::async_generator_plan((&*state).into(), completion),
            crate::vm::async_iterators::AsyncGeneratorPlan::EnqueueOnly
        );
        if should_drive && let Err(failure) = self.drive_async_generator(generator) {
            let (reason, origin, fatal) = match failure {
                EvalFailure::Runtime(kind) => (Value::UNDEFINED, ThrowOrigin::Bytecode, Some(kind)),
                failure => {
                    let (reason, origin) = self.promise_rejection_value(failure)?;
                    (reason, origin, None)
                }
            };
            let request = self.pop_async_generator_front(generator)?;
            self.reject_promise(request.capability, reason, origin)
                .map_err(EvalFailure::Runtime)?;
            let drained = self.drive_async_generator(generator);
            if let Some(kind) = fatal {
                return Err(EvalFailure::Runtime(kind));
            }
            drained?;
        }
        Ok(capability)
    }

    /// Iteratively serves the request queue. At most one request drives the
    /// body at a time: a drive either parks the generator in `AwaitingOperand`
    /// or `AwaitingYield` (returning until a Promise reaction resumes it), or
    /// settles the front request and loops to serve the next one. A completed
    /// generator drains every queued request with `{value: undefined,
    /// done: true}`.
    pub(crate) fn drive_async_generator(&mut self, generator: Value) -> Result<(), EvalFailure> {
        loop {
            let plan = {
                let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)?
                else {
                    return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                        value: generator,
                    }));
                };
                let HeapEntry::AsyncGenerator { state, queue, .. } = &self.heap[index] else {
                    return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                        value: generator,
                    }));
                };
                let Some(request) = queue.front() else {
                    return Ok(());
                };
                crate::vm::async_iterators::async_generator_plan(state.into(), request.completion)
            };

            use crate::vm::async_iterators::AsyncGeneratorPlan;
            match plan {
                AsyncGeneratorPlan::EnqueueOnly => return Ok(()),
                AsyncGeneratorPlan::DrainNext => {
                    let request = self.pop_async_generator_front(generator)?;
                    let result = self.iterator_result(Value::UNDEFINED, true)?;
                    self.resolve_promise(request.capability, result)
                        .map_err(EvalFailure::Runtime)?;
                }
                AsyncGeneratorPlan::DrainThrow { value, origin } => {
                    let request = self.pop_async_generator_front(generator)?;
                    self.reject_promise(request.capability, value, origin)
                        .map_err(EvalFailure::Runtime)?;
                }
                AsyncGeneratorPlan::AwaitReturn(value) => {
                    self.take_async_generator_state(generator)?;
                    let result = self
                        .replace_async_generator_state(
                            generator,
                            AsyncGeneratorState::AwaitingReturn,
                        )
                        .map_err(EvalFailure::Runtime)
                        .and_then(|()| self.await_promise_for_generator(value, generator));
                    if result.is_err() {
                        self.complete_async_generator(generator)?;
                    }
                    return result;
                }
                AsyncGeneratorPlan::SettleThrow { value, origin } => {
                    self.take_async_generator_state(generator)?;
                    let request = self.pop_async_generator_front(generator)?;
                    self.complete_async_generator(generator)?;
                    self.reject_promise(request.capability, value, origin)
                        .map_err(EvalFailure::Runtime)?;
                }
                AsyncGeneratorPlan::StartDrive => {
                    let state = self.take_async_generator_state(generator)?;
                    let AsyncGeneratorState::SuspendedStart(start) = state else {
                        unreachable!("async generator plan selected a non-start state")
                    };
                    let stop_depth = self.frames.len();
                    let return_to = self.frames.last().map(|frame| ReturnTo {
                        destination: None,
                        call_pc: frame.pc,
                        constructed: None,
                    });
                    let pushed = self
                        .push_frame(ActivationRequest {
                            target: start.target,
                            captures: &start.captures,
                            context: start.context,
                            this_value: start.this_value,
                            new_target: start.new_target,
                            arguments: &start.args,
                            return_to,
                        })
                        .map_err(|error| EvalFailure::Runtime(error.kind));
                    let step = match pushed {
                        Ok(()) => self.drive_async_generator_activation(stop_depth, None),
                        Err(failure) => Err(failure),
                    };
                    self.settle_async_generator_step(generator, step)?;
                }
                AsyncGeneratorPlan::AwaitResumption(value) => {
                    let state = self.take_async_generator_state(generator)?;
                    let AsyncGeneratorState::SuspendedYield(activation) = state else {
                        unreachable!("async generator plan selected a non-yield state")
                    };
                    let register_count = activation.registers.len();
                    let result = self
                        .replace_async_generator_state(
                            generator,
                            AsyncGeneratorState::AwaitingResumption(activation),
                        )
                        .map_err(EvalFailure::Runtime)
                        .and_then(|()| self.await_promise_for_generator(value, generator));
                    if result.is_err() {
                        self.release_suspended_activation_registers(register_count);
                        self.complete_async_generator(generator)?;
                    }
                    return result;
                }
                AsyncGeneratorPlan::Drive(completion) => {
                    let state = self.take_async_generator_state(generator)?;
                    let AsyncGeneratorState::SuspendedYield(activation) = state else {
                        unreachable!("async generator plan selected a non-yield state")
                    };
                    let stop_depth = self.frames.len();
                    let return_to = self.frames.last().map(|frame| ReturnTo {
                        destination: None,
                        call_pc: frame.pc,
                        constructed: None,
                    });
                    let step = self
                        .push_resumed_generator_frame(activation, completion, return_to)
                        .and_then(|()| self.drive_async_generator_activation(stop_depth, None));
                    self.settle_async_generator_step(generator, step)?;
                }
            }
        }
    }

    /// Runs the body of an async generator from the current frame top under
    /// callback, async, AND generator boundaries at one depth. The `Await`
    /// opcode routes itself to the async suspension slot and `Suspend` (yield)
    /// to the generator slot, so one frame can be driven by both stacks.
    pub(super) fn drive_async_generator_activation(
        &mut self,
        stop_depth: usize,
        inject: Option<(Value, ThrowOrigin, usize)>,
    ) -> Result<AsyncGeneratorStep, EvalFailure> {
        self.last_completion = None;
        self.pending_async_suspend = None;
        self.pending_generator_resume = None;
        self.callback_boundaries.push(stop_depth);
        self.async_boundaries.push(stop_depth);
        self.generator_boundaries.push(stop_depth);
        let result = match inject {
            None => self.run_loop(stop_depth),
            Some((value, origin, faulting_pc)) => match self.throw(value, origin, faulting_pc) {
                Ok(()) => self.run_loop(stop_depth),
                Err(error) => Err(error),
            },
        };
        self.generator_boundaries
            .pop()
            .expect("async generator execution owns its yield boundary");
        self.async_boundaries
            .pop()
            .expect("async generator execution owns its await boundary");
        self.callback_boundaries
            .pop()
            .expect("async generator execution owns its unwind boundary");
        match result {
            Ok(Some(execution)) => Ok(AsyncGeneratorStep::Return(execution.value)),
            Ok(None) => {
                if let Some((awaited, activation)) = self.pending_async_suspend.take() {
                    return Ok(AsyncGeneratorStep::Await {
                        awaited,
                        activation,
                    });
                }
                if let Some(GeneratorResume::Yield { value, activation }) =
                    self.pending_generator_resume.take()
                {
                    return Ok(AsyncGeneratorStep::Yield { value, activation });
                }
                let value = self.last_completion.take().unwrap_or(Value::UNDEFINED);
                Ok(AsyncGeneratorStep::Return(value))
            }
            Err(error) => {
                self.unwind_frames_to(stop_depth);
                match error.kind {
                    RuntimeErrorKind::UncaughtThrow { value, origin, .. } => {
                        Ok(AsyncGeneratorStep::Throw { value, origin })
                    }
                    kind => Err(EvalFailure::Runtime(kind)),
                }
            }
        }
    }

    /// Settles one drive step. `Await` and `Yield` park the generator and arm
    /// Promise reactions without touching the queue; a return parks in
    /// `AwaitingReturn` and awaits the return value before the front request
    /// settles; a throw pops the front request, rejects it, and completes the
    /// generator so the drive loop drains the remainder. Every failure path
    /// releases the suspended registers and completes the generator.
    pub(super) fn settle_async_generator_step(
        &mut self,
        generator: Value,
        step: Result<AsyncGeneratorStep, EvalFailure>,
    ) -> Result<(), EvalFailure> {
        match step {
            Ok(AsyncGeneratorStep::Await {
                awaited,
                activation,
            }) => {
                let register_count = activation.registers.len();
                let result = self
                    .replace_async_generator_state(
                        generator,
                        AsyncGeneratorState::AwaitingOperand(activation),
                    )
                    .map_err(EvalFailure::Runtime)
                    .and_then(|()| self.await_promise_for_generator(awaited, generator));
                if result.is_err() {
                    self.release_suspended_activation_registers(register_count);
                    self.complete_async_generator(generator)?;
                }
                result
            }
            Ok(AsyncGeneratorStep::Yield { value, activation }) => {
                let register_count = activation.registers.len();
                let result = self
                    .replace_async_generator_state(
                        generator,
                        AsyncGeneratorState::AwaitingYield(activation),
                    )
                    .map_err(EvalFailure::Runtime)
                    .and_then(|()| self.await_promise_for_generator(value, generator));
                if result.is_err() {
                    self.release_suspended_activation_registers(register_count);
                    self.complete_async_generator(generator)?;
                }
                result
            }
            Ok(AsyncGeneratorStep::Return(value)) => {
                // AsyncGeneratorAwaitReturn: the return value is awaited
                // before the front request settles `done: true`; the body is
                // gone, so no activation registers stay charged. The queue is
                // untouched until the awaited value settles the front request.
                let result = self
                    .replace_async_generator_state(generator, AsyncGeneratorState::AwaitingReturn)
                    .map_err(EvalFailure::Runtime)
                    .and_then(|()| self.await_promise_for_generator(value, generator));
                if result.is_err() {
                    self.complete_async_generator(generator)?;
                }
                result
            }
            Ok(AsyncGeneratorStep::Throw { value, origin }) => {
                let request = self.pop_async_generator_front(generator)?;
                self.complete_async_generator(generator)?;
                self.reject_promise(request.capability, value, origin)
                    .map_err(EvalFailure::Runtime)
            }
            Err(failure) => {
                self.complete_async_generator(generator)?;
                Err(failure)
            }
        }
    }

    /// Resolves the awaited (or yielded) value through Promise resolution and
    /// attaches the two generator resume reactions. An already-settled Promise
    /// costs exactly one microtask tick, mirroring `await_promise`.
    pub(super) fn await_promise_for_generator(
        &mut self,
        awaited: Value,
        generator: Value,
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
                PromiseReaction::AsyncGeneratorFulfill {
                    generator,
                    context: self.context_global,
                }
            } else {
                PromiseReaction::AsyncGeneratorReject {
                    generator,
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
        fulfill_reactions.push(PromiseReaction::AsyncGeneratorFulfill { generator, context });
        reject_reactions.push(PromiseReaction::AsyncGeneratorReject { generator, context });
        Ok(())
    }

    /// Resumes a parked async generator inside its Promise reaction job.
    /// Fulfillment of an `Await` operand writes the value to `Await.dst`;
    /// fulfillment of a `yield` operand settles the front request with
    /// `{value, done: false}`; fulfillment of a returned value settles the
    /// front request with `{value, done: true}` and drains the queue. Either
    /// rejection injects the throw at the suspension pc so a covering
    /// `try`/`catch` runs, except a rejected return value, which rejects the
    /// front request and drains the queue. Any other state is a hard
    /// invariant violation.
    pub(super) fn resume_async_generator(
        &mut self,
        generator: Value,
        value: Value,
        rejection: Option<ThrowOrigin>,
    ) -> Result<(), RuntimeErrorKind> {
        let state = self
            .take_async_generator_state(generator)
            .map_err(|failure| async_generator_kind(generator, failure))?;
        match (state, rejection) {
            (AsyncGeneratorState::AwaitingYield(activation), None) => {
                let request = self
                    .pop_async_generator_front(generator)
                    .map_err(|failure| async_generator_kind(generator, failure))?;
                let register_count = activation.registers.len();
                match self.iterator_result(value, false) {
                    Err(failure) => {
                        self.release_suspended_activation_registers(register_count);
                        self.complete_async_generator(generator)
                            .map_err(|failure| async_generator_kind(generator, failure))?;
                        self.reject_promise_failure(request.capability, failure)
                            .map_err(|failure| async_generator_kind(generator, failure))
                    }
                    Ok(result) => {
                        if let Err(kind) = self.replace_async_generator_state(
                            generator,
                            AsyncGeneratorState::SuspendedYield(activation),
                        ) {
                            self.release_suspended_activation_registers(register_count);
                            return Err(kind);
                        }
                        self.resolve_promise(request.capability, result)?;
                        self.drive_async_generator(generator)
                            .map_err(|failure| async_generator_kind(generator, failure))
                    }
                }
            }
            (AsyncGeneratorState::AwaitingReturn, rejection) => {
                let request = self
                    .pop_async_generator_front(generator)
                    .map_err(|failure| async_generator_kind(generator, failure))?;
                self.complete_async_generator(generator)
                    .map_err(|failure| async_generator_kind(generator, failure))?;
                match rejection {
                    Some(origin) => self.reject_promise(request.capability, value, origin)?,
                    None => {
                        let result = self
                            .iterator_result(value, true)
                            .map_err(|failure| async_generator_kind(generator, failure))?;
                        self.resolve_promise(request.capability, result)?;
                    }
                }
                self.drive_async_generator(generator)
                    .map_err(|failure| async_generator_kind(generator, failure))
            }
            (AsyncGeneratorState::AwaitingOperand(activation), None) => self
                .drive_resumed_async_generator(
                    generator,
                    activation,
                    GeneratorCompletion::Normal(value),
                    None,
                ),
            (AsyncGeneratorState::AwaitingOperand(activation), Some(origin)) => {
                let suspend_pc = activation
                    .resume_token
                    .checked_sub(1)
                    .expect("suspended async generator token is nonzero")
                    as usize;
                self.drive_resumed_async_generator(
                    generator,
                    activation,
                    GeneratorCompletion::Normal(Value::UNDEFINED),
                    Some((value, origin, suspend_pc)),
                )
            }
            (AsyncGeneratorState::AwaitingResumption(activation), None) => self
                .drive_resumed_async_generator(
                    generator,
                    activation,
                    GeneratorCompletion::Return(value),
                    None,
                ),
            (AsyncGeneratorState::AwaitingResumption(activation), Some(origin)) => {
                // The suspension is a Suspend instruction with a mode
                // register; re-enter with Throw(value) and let the
                // compiler's inline abrupt dispatch handle it — no inject.
                self.drive_resumed_async_generator(
                    generator,
                    activation,
                    GeneratorCompletion::Throw { value, origin },
                    None,
                )
            }
            (AsyncGeneratorState::AwaitingYield(activation), Some(origin)) => {
                let suspend_pc = activation
                    .resume_token
                    .checked_sub(1)
                    .expect("suspended async generator token is nonzero")
                    as usize;
                self.drive_resumed_async_generator(
                    generator,
                    activation,
                    GeneratorCompletion::Normal(Value::UNDEFINED),
                    Some((value, origin, suspend_pc)),
                )
            }
            (
                state @ (AsyncGeneratorState::SuspendedStart(_)
                | AsyncGeneratorState::SuspendedYield(_)
                | AsyncGeneratorState::Completed),
                _,
            ) => {
                let register_count = match &state {
                    AsyncGeneratorState::SuspendedYield(activation) => activation.registers.len(),
                    _ => 0,
                };
                self.release_suspended_activation_registers(register_count);
                self.complete_async_generator(generator)
                    .map_err(|failure| async_generator_kind(generator, failure))?;
                Err(RuntimeErrorKind::InvalidValue { value: generator })
            }
            (AsyncGeneratorState::Executing, _) => {
                unreachable!("take_async_generator_state rejects an executing generator")
            }
        }
    }

    /// Pushes a parked activation back on the frame stack and drives it under
    /// the three-boundary activation runner, then settles the step against
    /// the request queue. On fulfillment the awaited value lands in the
    /// suspension's `dst`; on rejection the throw is injected at the
    /// suspension pc and `dst` stays undefined, mirroring `resume_async`.
    pub(super) fn drive_resumed_async_generator(
        &mut self,
        generator: Value,
        activation: SuspendedActivation,
        completion: GeneratorCompletion,
        inject: Option<(Value, ThrowOrigin, usize)>,
    ) -> Result<(), RuntimeErrorKind> {
        let stop_depth = self.frames.len();
        let return_to = self.frames.last().map(|frame| ReturnTo {
            destination: None,
            call_pc: frame.pc,
            constructed: None,
        });
        let step = self
            .push_resumed_generator_frame(activation, completion, return_to)
            .and_then(|()| self.drive_async_generator_activation(stop_depth, inject));
        match self.settle_async_generator_step(generator, step) {
            // A completing step (throw) leaves the queue for the drain loop;
            // a parking step makes the drain loop return immediately.
            Ok(()) => self
                .drive_async_generator(generator)
                .map_err(|failure| async_generator_kind(generator, failure)),
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Err(_) => Err(RuntimeErrorKind::InvalidValue { value: generator }),
        }
    }

    /// Takes the generator state out of an `Awaiting*` park (or any resumable
    /// state), leaving `Executing` behind. A resume in a non-resumable state
    /// is a hard invalid-state error, mirroring `take_async_activation`.
    pub(super) fn take_async_generator_state(
        &mut self,
        generator: Value,
    ) -> Result<AsyncGeneratorState, EvalFailure> {
        let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        let HeapEntry::AsyncGenerator { state, .. } = &mut self.heap[index] else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        match std::mem::replace(state, AsyncGeneratorState::Executing) {
            AsyncGeneratorState::Executing => {
                Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                    value: generator,
                }))
            }
            taken => Ok(taken),
        }
    }

    /// Pops the front `.next()` request, which the current drive settles
    /// exactly once. The queue is never popped by await/yield parking.
    pub(super) fn pop_async_generator_front(
        &mut self,
        generator: Value,
    ) -> Result<AsyncGeneratorRequest, EvalFailure> {
        let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        let HeapEntry::AsyncGenerator { queue, .. } = &mut self.heap[index] else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        queue
            .pop_front()
            .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }))
    }

    pub(super) fn replace_async_generator_state(
        &mut self,
        generator: Value,
        next: AsyncGeneratorState,
    ) -> Result<(), RuntimeErrorKind> {
        let Some(index) = self.runtime_slot(generator)? else {
            return Err(RuntimeErrorKind::InvalidValue { value: generator });
        };
        let HeapEntry::AsyncGenerator { state, .. } = &mut self.heap[index] else {
            return Err(RuntimeErrorKind::InvalidValue { value: generator });
        };
        if !matches!(state, AsyncGeneratorState::Executing) {
            return Err(RuntimeErrorKind::InvalidValue { value: generator });
        }
        *state = next;
        Ok(())
    }

    pub(super) fn complete_async_generator(&mut self, generator: Value) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        let HeapEntry::AsyncGenerator { state, .. } = &mut self.heap[index] else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        *state = AsyncGeneratorState::Completed;
        Ok(())
    }
}
