use super::*;

const fn next_tick_entry_bytes(arg_count: usize) -> usize {
    std::mem::size_of::<(Value, Vec<Value>, Option<Value>)>()
        .saturating_add(arg_count.saturating_mul(std::mem::size_of::<Value>()))
}

impl<'a, H: Host> Machine<'a, H> {
    #[must_use]
    pub fn new(program: &'a Program<Verified>, host: &'a mut H, limits: Limits) -> Self {
        let module = &program
            .module(program.entry())
            .expect("verified program entry exists")
            .code;
        Self::build(
            Some(program),
            module,
            host,
            limits,
            CancellationToken::new(),
        )
    }

    /// Constructs a machine bound to a caller-supplied cancellation token.
    /// The token is checked at fuel, microtask, timer, and quiescence
    /// checkpoints; triggering it aborts execution with
    /// [`RuntimeErrorKind::Cancelled`].
    #[must_use]
    pub fn new_with_cancel(
        program: &'a Program<Verified>,
        host: &'a mut H,
        limits: Limits,
        cancel: CancellationToken,
    ) -> Self {
        let module = &program
            .module(program.entry())
            .expect("verified program entry exists")
            .code;
        Self::build(Some(program), module, host, limits, cancel)
    }

    pub(super) fn build(
        program: Option<&'a Program<Verified>>,
        module: &'a Module<Verified>,
        host: &'a mut H,
        limits: Limits,
        cancel: CancellationToken,
    ) -> Self {
        let entry = module.entry().get() as usize;
        let module_id = program.map_or(ModuleId::new(0), Program::entry);
        let frame = Frame::new(
            &module.functions()[entry],
            ActivationRequest {
                target: RuntimeFunction {
                    module: module_id,
                    function: FunctionId::new(entry as u32),
                },
                captures: &[],
                context: None,
                this_value: Value::UNDEFINED,
                new_target: Value::UNDEFINED,
                arguments: &[],
                return_to: None,
            },
        );
        let live_registers = frame.registers.len();
        let mut heap = Heap::default();
        let mut atoms = AtomTable::default();
        let mut shapes = ShapeTable::new();
        let timers_available = host.timers().is_some();
        let script_compiler = host.script_compiler().is_some();
        let mut intrinsics = intrinsics::Intrinsics::<H>::initialize(
            &mut heap,
            &mut atoms,
            &mut shapes,
            timers_available,
            script_compiler,
        );
        let global_object = intrinsics
            .global("globalThis")
            .expect("host objects install globalThis");
        let installed_external = external_modules::install(
            &mut heap,
            &mut atoms,
            &mut shapes,
            &mut intrinsics.builtins,
            intrinsics.object_prototype,
            script_compiler,
        );
        if let Some(program) = program {
            preintern_program_names(&mut atoms, program);
        } else {
            preintern_module_code(&mut atoms, module);
        }
        let vm_context_marker = intrinsics::push(
            &mut heap,
            HeapEntry::PrivateName {
                description: EcmaString::encode("vm context"),
            },
        );
        let template_objects = intrinsics::push(
            &mut heap,
            HeapEntry::Array {
                kind: ArrayElementKind::for_elements(&[]),
                elements: Vec::new(),
                properties: PropertyMap::default(),
                prototype: None,
                extensible: true,
                length_writable: true,
            },
        );
        let argv_text = host.argv().to_vec();
        let argv_values: Vec<Value> = argv_text
            .into_iter()
            .map(|text| intrinsics::push(&mut heap, HeapEntry::String(EcmaString::encode(&text))))
            .collect();
        let process = intrinsics
            .global("process")
            .expect("host objects install process");
        let Some(Decoded::HeapRef(process_id)) = process.decode() else {
            unreachable!("process is an engine object");
        };
        let process_index = process_id.slot() as usize - 1;
        let HeapEntry::Object { properties, .. } = &heap[process_index] else {
            unreachable!("process is an ordinary object");
        };
        let Some(Property::Data { value: argv, .. }) =
            properties.get_ascii(&shapes, &atoms, "argv")
        else {
            unreachable!("process owns argv");
        };
        let Some(Decoded::HeapRef(argv_id)) = argv.decode() else {
            unreachable!("process.argv is an engine array");
        };
        let argv_index = argv_id.slot() as usize - 1;
        install_element_vector(&mut heap, argv_index, argv_values);
        let intrinsic_slots = heap.len();
        heap.mark_old_prefix(intrinsic_slots);
        let slot_bytes = vec![0; intrinsic_slots];
        let intrinsic_slot_credits = vec![0; intrinsic_slots];
        let fuel = limits.fuel;
        Self {
            program,
            module,
            host,
            gc: gc::GcState::new(&limits),
            limits,
            native_roots: Vec::new(),
            regexp_cache: Vec::new(),
            array_join_stack: Vec::new(),
            kept_alive: Vec::new(),
            builtin_temporaries: Vec::new(),
            callback_results: Vec::new(),
            results_floor: 0,
            in_builtin: false,
            running_jobs: Vec::new(),
            fuel,
            frames: vec![frame],
            heap,
            slot_bytes,
            intrinsic_slot_credits,
            machine_bytes: 0,
            intrinsic_slots,
            vacant_count: 0,
            heap_bytes: 0,
            live_registers,
            native_depth: 0,
            stack_base: stack_position(),
            last_completion: None,
            callback_boundaries: Vec::new(),
            generator_boundaries: Vec::new(),
            pending_generator_resume: None,
            async_boundaries: Vec::new(),
            pending_async_suspend: None,
            exiting: false,
            exit_code: None,
            next_tick_queue: VecDeque::new(),
            microtasks: VecDeque::new(),
            async_waiters: BTreeMap::new(),
            next_async_waiter: 0,
            finalization_cleanup_queue: VecDeque::new(),
            microtask_drain_active: false,
            next_timer_id: Some(1),
            next_timer_sequence: Some(0),
            next_timer_generation: Some(0),
            timers: BTreeMap::new(),
            ready_timers: BTreeSet::new(),
            timer_watermark: None,
            timer_checkpoint_active: false,
            global_object,
            vm_context_marker,
            context_global: None,
            registry: ModuleRegistry {
                external: installed_external
                    .into_iter()
                    .map(|module| {
                        let mut exports: BTreeMap<_, _> = module
                            .exports
                            .into_iter()
                            .map(|(name, value)| (name, ExternalExport { value, cell: None }))
                            .collect();
                        exports.insert(
                            EcmaString::encode("default"),
                            ExternalExport {
                                value: module.namespace,
                                cell: None,
                            },
                        );
                        (
                            module.specifier,
                            ExternalModuleInstance {
                                namespace: module.namespace,
                                exports,
                                internals: module.internals,
                            },
                        )
                    })
                    .collect(),
                ..ModuleRegistry::default()
            },
            dynamic_base: program.map_or(1, |program| program.modules().len()),
            dynamic: Vec::new(),
            missing_global: None,
            template_objects,
            template_sites: BTreeMap::new(),
            current_builtin_id: None,
            current_new_target: Value::UNDEFINED,
            has_instance_symbol: None,
            intrinsics,
            cancel,
            atoms,
            shapes,
            property_sites: BTreeMap::new(),
        }
    }

    pub(crate) fn enqueue_next_tick(
        &mut self,
        callback: Value,
        arg_slice: &[Value],
    ) -> Result<(), RuntimeErrorKind> {
        self.ensure_microtask_capacity(1)?;
        let retained_bytes = next_tick_entry_bytes(arg_slice.len());
        self.charge_machine(retained_bytes)?;
        let mut tick_args = Vec::new();
        if tick_args.try_reserve_exact(arg_slice.len()).is_err()
            || self.next_tick_queue.try_reserve(1).is_err()
        {
            self.refund_machine(retained_bytes);
            return Err(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: self.limits.max_heap_bytes,
            });
        }
        tick_args.extend_from_slice(arg_slice);
        self.next_tick_queue
            .push_back((callback, tick_args, self.context_global));
        Ok(())
    }

    pub(crate) fn cancel_pending_timers_on_exit(&mut self) {
        let timer_ids: Vec<u64> = self.timers.keys().copied().collect();
        self.timers.clear();
        self.ready_timers.clear();
        if let Some(provider) = self.host.timers() {
            for id in timer_ids {
                let _ = provider.cancel(id);
            }
        }
    }

    /// Evaluates the program, drives the automatic event loop to quiescence,
    /// and returns the synchronous [`Execution`] snapshot taken right after
    /// evaluation. Callbacks may mutate globals and append host output, but
    /// the returned value and entry register snapshot stay those of the
    /// synchronous evaluation.
    pub(crate) fn set_process_exit_code(&mut self, code: i32) {
        self.exit_code = Some(code);
        self.host.set_exit_code(code);
    }

    pub(crate) fn clear_process_exit_code(&mut self) {
        self.exit_code = None;
        self.host.clear_exit_code();
    }

    pub(crate) const fn effective_exit_code(&self, fallback: i32) -> i32 {
        match self.exit_code {
            Some(code) => code,
            None => fallback,
        }
    }

    pub(crate) fn exiting_exit_code(&self, fallback: i32) -> i32 {
        self.exit_code
            .or_else(|| self.host.exit_code())
            .unwrap_or(fallback)
    }

    pub(crate) fn exited_execution(&self) -> Execution {
        Execution {
            outcome: ExecutionOutcome {
                stdout: Vec::new(),
                exit_code: self.exiting_exit_code(0),
            },
            value: Value::UNDEFINED,
            link: Value::UNDEFINED,
            entry_registers: Vec::new(),
        }
    }

    pub fn run(mut self) -> Result<Execution, RuntimeError> {
        let mut execution = match self.evaluate() {
            Ok(execution) => execution,
            Err(error) if self.exiting && matches!(error.kind, RuntimeErrorKind::Cancelled) => {
                self.cancel_pending_timers_on_exit();
                return Ok(self.exited_execution());
            }
            Err(mut error) => {
                self.enrich_uncaught_throw(&mut error);
                self.cancel_pending_timers_on_exit();
                return Err(error);
            }
        };
        if self.exiting {
            self.cancel_pending_timers_on_exit();
            execution.outcome.exit_code = self.exiting_exit_code(execution.outcome.exit_code);
            return Ok(execution);
        }
        if let Err(mut error) = self.run_to_quiescence() {
            if self.exiting && matches!(error.kind, RuntimeErrorKind::Cancelled) {
                self.cancel_pending_timers_on_exit();
                execution.outcome.exit_code = self.exiting_exit_code(execution.outcome.exit_code);
                return Ok(execution);
            }
            self.enrich_uncaught_throw(&mut error);
            self.cancel_pending_timers_on_exit();
            return Err(error);
        }
        self.cancel_pending_timers_on_exit();
        execution.outcome.exit_code = self.effective_exit_code(execution.outcome.exit_code);
        Ok(execution)
    }

    /// Evaluates the program without draining queued microtasks.
    ///
    /// When the entry module suspends on top-level await, this drives the
    /// automatic event loop — microtask checkpoints first, then one timer
    /// turn at a time — only until the entry's evaluation Promise settles,
    /// and returns the entry [`Execution`] before any unrelated later timer.
    /// Timers still live at settlement stay queued for [`Self::run_to_quiescence`].
    /// An entry whose awaited work enqueues nothing and leaves no live timer
    /// fails with [`RuntimeErrorKind::ModuleEvaluationStalled`].
    ///
    /// Otherwise the machine remains available for an explicit
    /// [`Self::drain_microtasks`] checkpoint.
    pub fn evaluate(&mut self) -> Result<Execution, RuntimeError> {
        #[cfg(test)]
        self.gc.stress_from_environment();
        let result = (|| {
            if let Some(program) = self.program {
                let entry = program.entry();
                self.frames.clear();
                self.live_registers = 0;
                self.instantiate_modules()?;
                return self.evaluate_instantiated_module(entry);
            }
            Ok(self
                .run_loop(0)?
                .expect("the entry frame completes before the run loop stops"))
        })();
        self.clear_kept_alive_for_job();
        result
    }

    /// Evaluates one module of an already-instantiated program and returns
    /// its entry [`Execution`]. Runs the module DFS (synchronous fast paths
    /// stay synchronous) and, only when the entry suspends on top-level
    /// await, drives the bounded outer loop until the entry's evaluation
    /// Promise settles. Never calls `instantiate_modules` or
    /// `run_to_quiescence`: the native backend delegates whole async static
    /// graphs here, and `run` drains to quiescence afterwards.
    pub(crate) fn evaluate_instantiated_module(
        &mut self,
        module: ModuleId,
    ) -> Result<Execution, RuntimeError> {
        match self.evaluate_module(module)? {
            ModuleStart::Settled(result) => result,
            ModuleStart::Pending(pending) => self.drive_entry_to_settlement(pending, module),
            ModuleStart::Cached => Err(self.program_error(
                module,
                RuntimeErrorKind::InvalidVerifiedProgram {
                    module,
                    instruction: Instruction::Halt,
                },
            )),
        }
    }

    /// Drives the outer event loop for one pending root entry: microtasks run
    /// to emptiness, then one expired timer per turn, until the entry's
    /// evaluation Promise settles. The settlement check runs after every full
    /// microtask checkpoint and before any timer wait, so no wakeup is lost
    /// and no timer beyond the settling turn fires here. A never-settling
    /// entry with no live timer is a stall, not a hang.
    pub(super) fn drive_entry_to_settlement(
        &mut self,
        pending: ModulePending,
        entry: ModuleId,
    ) -> Result<Execution, RuntimeError> {
        self.with_native_roots(&[pending.record, pending.promise], |machine| {
            machine.settle_pending_entry(pending, entry)
        })
    }

    pub(super) fn settle_pending_entry(
        &mut self,
        pending: ModulePending,
        entry: ModuleId,
    ) -> Result<Execution, RuntimeError> {
        let mut batch_sequence_end = 0_u64;
        loop {
            self.drain_microtasks_automatic()?;
            if self
                .promise_is_settled(pending.promise)
                .map_err(|kind| self.program_error(entry, kind))?
            {
                break;
            }
            if !self.has_due_batch_timers(batch_sequence_end) {
                if !self.has_refed_timers() {
                    return Err(self.program_error(
                        entry,
                        RuntimeErrorKind::ModuleEvaluationStalled { module: entry },
                    ));
                }
                match self.wait_for_timer_expiry_state()? {
                    TimerWait::Ready => {}
                    TimerWait::Stale => continue,
                    TimerWait::Idle => {
                        return Err(self.checkpoint_error(
                            RuntimeErrorKind::TimerProviderFailure {
                                message: "the timer provider lost a live machine timer".to_owned(),
                            },
                        ));
                    }
                }
                batch_sequence_end = self.begin_ready_timer_batch()?;
            }
            let run = self.run_expired_timer_with_cutoff(false, Some(batch_sequence_end))?;
            if let Some(exception) = run.uncaught.into_iter().next() {
                return Err(self.checkpoint_error(RuntimeErrorKind::UncaughtThrow {
                    value: exception.value,
                    origin: exception.origin,
                    constructor_name: None,
                    message: None,
                }));
            }
        }
        self.take_async_module_completion(pending.record, entry)
            .map_err(|kind| self.program_error(entry, kind))?
    }

    fn has_due_batch_timers(&self, batch_sequence_end: u64) -> bool {
        self.ready_timers
            .iter()
            .any(|&(_, sequence)| sequence < batch_sequence_end)
    }

    fn begin_ready_timer_batch(&mut self) -> Result<u64, RuntimeError> {
        if self.timer_checkpoint_active {
            return Err(self.checkpoint_error(RuntimeErrorKind::TimerCheckpointReentry));
        }
        self.timer_checkpoint_active = true;
        let poll_result = self
            .poll_timer_expiries()
            .map_err(|kind| self.checkpoint_error(kind));
        self.timer_checkpoint_active = false;
        poll_result?;
        Ok(self.next_timer_sequence.unwrap_or(u64::MAX))
    }

    /// Runs at most one expired live timer callback.
    ///
    /// This explicit checkpoint never drains microtasks. Expiry reports only
    /// advance a monotonic watermark; visible delivery is ordered by the
    /// machine-owned `(deadline, sequence)` key.
    pub fn run_one_expired_timer(&mut self) -> Result<TimerRun, RuntimeError> {
        self.run_expired_timer_with_cutoff(true, None)
    }

    fn run_expired_timer_with_cutoff(
        &mut self,
        poll_first: bool,
        sequence_cutoff: Option<u64>,
    ) -> Result<TimerRun, RuntimeError> {
        if self.timer_checkpoint_active {
            return Err(self.checkpoint_error(RuntimeErrorKind::TimerCheckpointReentry));
        }
        self.timer_checkpoint_active = true;
        let result = (|| {
            if poll_first {
                self.poll_timer_expiries()
                    .map_err(|kind| self.checkpoint_error(kind))?;
            }
            let next_order = match sequence_cutoff {
                Some(cutoff) => self
                    .ready_timers
                    .iter()
                    .copied()
                    .find(|&(_, sequence)| sequence < cutoff),
                None => self.ready_timers.first().copied(),
            };
            let Some(order) = next_order else {
                return Ok(TimerRun::default());
            };
            let Some(id) = self.timers.iter().find_map(|(id, timer)| {
                ((timer.deadline_ms, timer.sequence) == order).then_some(*id)
            }) else {
                return Err(self.checkpoint_error(RuntimeErrorKind::InvalidValue {
                    value: Value::UNDEFINED,
                }));
            };
            // Preserve both the ready key and live record when fuel is empty.
            self.consume_fuel(1)
                .map_err(|kind| self.checkpoint_error(kind))?;
            self.collect_if_pending();
            self.ready_timers.remove(&order);
            let timer = self
                .timers
                .get(&id)
                .expect("ready timer remains live until after fuel charging")
                .clone();
            let mut report = TimerRun {
                executed: 1,
                uncaught: Vec::new(),
            };
            let callback_result = self.with_active_context(timer.context, |machine| {
                machine.call_value(timer.callback, timer.handle, &timer.arguments)
            });
            self.clear_kept_alive_for_job();
            match callback_result {
                Ok(_) => {}
                Err(EvalFailure::Runtime(kind)) => {
                    self.timers.remove(&id);
                    return Err(self.checkpoint_error(kind));
                }
                Err(failure) => {
                    let rejection = self.promise_rejection_value(failure);
                    let (value, origin) = match rejection {
                        Ok(pair) => pair,
                        Err(EvalFailure::Runtime(kind)) => {
                            self.timers.remove(&id);
                            return Err(self.checkpoint_error(kind));
                        }
                        Err(_) => {
                            self.timers.remove(&id);
                            return Err(self.checkpoint_error(RuntimeErrorKind::InvalidValue {
                                value: timer.callback,
                            }));
                        }
                    };
                    report.uncaught.try_reserve(1).map_err(|_| {
                        self.checkpoint_error(RuntimeErrorKind::HeapByteLimitExceeded {
                            limit: self.limits.max_heap_bytes,
                        })
                    })?;
                    report.uncaught.push(CallbackException { value, origin });
                }
            }
            // Re-arm a repeating interval with the same id and handle so
            // JavaScript retains its original Timeout reference. A new
            // sequence orders the next fire behind any timer armed during the
            // callback. A provider failure here is fatal to the checkpoint.
            if self.timers.remove(&id).is_some()
                && let Some(delay_ms) = timer.interval_delay
            {
                let sequence = self
                    .next_timer_sequence
                    .take()
                    .ok_or(
                        self.checkpoint_error(RuntimeErrorKind::TimerCapacityExceeded {
                            limit: self.limits.max_timers,
                        }),
                    )?;
                self.next_timer_sequence = sequence.checked_add(1);
                let generation = self
                    .next_timer_generation
                    .take()
                    .ok_or(
                        self.checkpoint_error(RuntimeErrorKind::TimerCapacityExceeded {
                            limit: self.limits.max_timers,
                        }),
                    )?;
                self.next_timer_generation = generation.checked_add(1);
                let deadline_ms = match self.host.timers() {
                    Some(provider) => provider.schedule(id, delay_ms).map_err(|error| {
                        self.checkpoint_error(RuntimeErrorKind::TimerProviderFailure {
                            message: error.to_string(),
                        })
                    })?,
                    None => {
                        return Err(self.checkpoint_error(
                            RuntimeErrorKind::TimerProviderFailure {
                                message: "timer capability is unavailable".to_owned(),
                            },
                        ));
                    }
                };
                if deadline_ms <= self.timer_watermark.unwrap_or(0) {
                    self.ready_timers.insert((deadline_ms, sequence));
                }
                let handle_index = match self.runtime_slot(timer.handle) {
                    Ok(Some(index)) => index,
                    Ok(None) => {
                        return Err(self.checkpoint_error(RuntimeErrorKind::InvalidValue {
                            value: timer.handle,
                        }));
                    }
                    Err(kind) => return Err(self.checkpoint_error(kind)),
                };
                let ref_key = self.intrinsics.builtins.timeout_ref_key();
                let refed = match &mut self.heap[handle_index] {
                    HeapEntry::Timeout {
                        generation: handle_generation,
                        properties,
                        ..
                    } => {
                        *handle_generation = generation;
                        ref_key
                            .as_ref()
                            .and_then(|key| properties.get(&self.shapes, key))
                            .is_none_or(|prop| {
                                !matches!(prop, Property::Data { value, .. } if *value == Value::FALSE)
                            })
                    }
                    _ => {
                        return Err(self.checkpoint_error(RuntimeErrorKind::InvalidValue {
                            value: timer.handle,
                        }));
                    }
                };
                self.timers.insert(
                    id,
                    TimerRecord {
                        callback: timer.callback,
                        arguments: timer.arguments,
                        handle: timer.handle,
                        context: timer.context,
                        deadline_ms,
                        sequence,
                        generation,
                        refed,
                        interval_delay: Some(delay_ms),
                    },
                );
            }
            Ok(report)
        })();
        self.timer_checkpoint_active = false;
        result
    }

    /// Blocks in the host provider until an expiry report is available.
    /// Returns whether at least one live timer became ready.
    pub(super) fn wait_for_timer_expiry_state(&mut self) -> Result<TimerWait, RuntimeError> {
        if self.timer_checkpoint_active {
            return Err(self.checkpoint_error(RuntimeErrorKind::TimerCheckpointReentry));
        }
        if !self.ready_timers.is_empty() {
            return Ok(TimerWait::Ready);
        }
        self.check_cancel()
            .map_err(|kind| self.checkpoint_error(kind))?;
        let cancel = self.cancel.clone();
        self.timer_checkpoint_active = true;
        let result = (|| {
            let wakeup = match self.host.timers() {
                Some(provider) => provider.wait_expired(&cancel),
                None => return Ok(TimerWait::Idle),
            }
            .map_err(|error| {
                self.checkpoint_error(RuntimeErrorKind::TimerProviderFailure {
                    message: error.to_string(),
                })
            })?;
            let Some(wakeup) = wakeup else {
                return if cancel.is_cancelled() {
                    Err(self.checkpoint_error(RuntimeErrorKind::Cancelled))
                } else {
                    Ok(TimerWait::Idle)
                };
            };
            self.promote_timer_wakeup(wakeup);
            Ok(if self.ready_timers.is_empty() {
                TimerWait::Stale
            } else {
                TimerWait::Ready
            })
        })();
        self.timer_checkpoint_active = false;
        result
    }

    /// Public convenience wrapper around [`Self::wait_for_timer_expiry_state`].
    ///
    /// Returns `true` if at least one live timer became ready, `false` if the
    /// provider reports an empty or stale pending set, and aborts on provider
    /// failure or cancellation.
    pub fn wait_for_timer_expiry(&mut self) -> Result<bool, RuntimeError> {
        match self.wait_for_timer_expiry_state()? {
            TimerWait::Ready => Ok(true),
            TimerWait::Stale | TimerWait::Idle => Ok(false),
        }
    }

    /// Returns whether any machine-owned live timer remains.
    #[must_use]
    pub fn has_pending_timers(&self) -> bool {
        !self.timers.is_empty()
    }

    /// Returns whether any machine-owned live refed timer remains to keep the
    /// automatic event loop alive.
    #[must_use]
    pub fn has_refed_timers(&self) -> bool {
        self.timers.values().any(|timer| timer.refed)
    }

    /// Drives the automatic event loop to quiescence after synchronous
    /// evaluation.
    ///
    /// Drains every queued microtask first. While a live machine timer
    /// remains, waits for one deadline to become ready, runs exactly one
    /// timer callback, and drains microtasks again. A timer created by a
    /// callback therefore waits for a later timer turn. The first uncaught
    /// `queueMicrotask` or timer callback exception stops the loop and becomes
    /// [`RuntimeErrorKind::UncaughtThrow`]; a timer exception is converted
    /// before any later drain, so its queued microtasks and later timers stay
    /// pending. Promise handler throws settle their derived promises and never
    /// abort the loop. Fatal runtime failures propagate unchanged.
    ///
    /// A stale report retries. A missing report or timer capability while a
    /// machine timer remains fails with [`RuntimeErrorKind::TimerProviderFailure`]
    /// instead of spinning. Existing fuel bounds recursive jobs and timers;
    /// exhausted work fails with [`RuntimeErrorKind::FuelExhausted`].
    pub(crate) fn run_to_quiescence(&mut self) -> Result<(), RuntimeError> {
        let mut batch_sequence_end = self
            .ready_timers
            .iter()
            .map(|&(_, sequence)| sequence.saturating_add(1))
            .max()
            .unwrap_or(0);
        loop {
            self.drain_microtasks_automatic()?;
            self.check_cancel()
                .map_err(|kind| self.checkpoint_error(kind))?;
            if !self.has_due_batch_timers(batch_sequence_end) {
                if !self.has_refed_timers() {
                    return Ok(());
                }
                match self.wait_for_timer_expiry_state()? {
                    TimerWait::Ready => {}
                    TimerWait::Stale => continue,
                    TimerWait::Idle => {
                        return Err(self.checkpoint_error(
                            RuntimeErrorKind::TimerProviderFailure {
                                message: "the timer provider lost a live machine timer".to_owned(),
                            },
                        ));
                    }
                }
                batch_sequence_end = self.begin_ready_timer_batch()?;
            }
            self.check_cancel()
                .map_err(|kind| self.checkpoint_error(kind))?;
            let run = self.run_expired_timer_with_cutoff(false, Some(batch_sequence_end))?;
            if let Some(exception) = run.uncaught.into_iter().next() {
                return Err(self.checkpoint_error(RuntimeErrorKind::UncaughtThrow {
                    value: exception.value,
                    origin: exception.origin,
                    constructor_name: None,
                    message: None,
                }));
            }
        }
    }

    pub(crate) fn schedule_timeout(
        &mut self,
        callback: Value,
        delay_ms: u32,
        arguments: Vec<Value>,
    ) -> Result<Value, EvalFailure> {
        self.schedule_timer(callback, delay_ms, arguments, None)
    }

    pub(crate) fn schedule_interval(
        &mut self,
        callback: Value,
        delay_ms: u32,
        arguments: Vec<Value>,
    ) -> Result<Value, EvalFailure> {
        self.schedule_timer(callback, delay_ms, arguments, Some(delay_ms))
    }

    pub(super) fn schedule_timer(
        &mut self,
        callback: Value,
        delay_ms: u32,
        arguments: Vec<Value>,
        interval_delay: Option<u32>,
    ) -> Result<Value, EvalFailure> {
        if self.timers.len() >= self.limits.max_timers {
            return Err(EvalFailure::Runtime(
                RuntimeErrorKind::TimerCapacityExceeded {
                    limit: self.limits.max_timers,
                },
            ));
        }
        let id = self.next_timer_id.take().ok_or(EvalFailure::Runtime(
            RuntimeErrorKind::TimerCapacityExceeded {
                limit: self.limits.max_timers,
            },
        ))?;
        self.next_timer_id = id.checked_add(1);
        let sequence = self.next_timer_sequence.take().ok_or(EvalFailure::Runtime(
            RuntimeErrorKind::TimerCapacityExceeded {
                limit: self.limits.max_timers,
            },
        ))?;
        self.next_timer_sequence = sequence.checked_add(1);
        let generation = self
            .next_timer_generation
            .take()
            .ok_or(EvalFailure::Runtime(
                RuntimeErrorKind::TimerCapacityExceeded {
                    limit: self.limits.max_timers,
                },
            ))?;
        self.next_timer_generation = generation.checked_add(1);
        let deadline_ms = self
            .host
            .timers()
            .ok_or(EvalFailure::Runtime(
                RuntimeErrorKind::TimerProviderFailure {
                    message: "timer capability is unavailable".to_owned(),
                },
            ))?
            .schedule(id, delay_ms)
            .map_err(|error| {
                EvalFailure::Runtime(RuntimeErrorKind::TimerProviderFailure {
                    message: error.to_string(),
                })
            })?;
        let prototype = self
            .intrinsics
            .builtins
            .timeout_prototype()
            .unwrap_or(self.intrinsics.object_prototype);
        let mut properties = PropertyMap::default();
        if let Some(ref_key) = self.intrinsics.builtins.timeout_ref_key() {
            properties.insert(
                &mut self.shapes,
                ref_key,
                Property::Data {
                    value: Value::TRUE,
                    writable: true,
                    enumerable: false,
                    configurable: false,
                },
            );
        }
        let handle = match self.allocate(HeapEntry::Timeout {
            id,
            generation,
            properties,
            prototype: Some(prototype),
            extensible: true,
        }) {
            Ok(handle) => handle,
            Err(kind) => {
                if let Some(provider) = self.host.timers() {
                    let _ = provider.cancel(id);
                }
                return Err(EvalFailure::Runtime(kind));
            }
        };
        self.timers.insert(
            id,
            TimerRecord {
                callback,
                arguments,
                handle,
                context: self.context_global,
                deadline_ms,
                sequence,
                generation,
                refed: true,
                interval_delay,
            },
        );
        Ok(handle)
    }

    pub(crate) fn clear_timeout(&mut self, handle: Value) -> Result<(), EvalFailure> {
        let (id, request_generation) = match handle.decode() {
            Some(Decoded::Int32(raw)) if (raw as i32) > 0 => (u64::from(raw), None),
            Some(Decoded::Number(number))
                if number.is_finite()
                    && number > 0.0
                    && number.fract() == 0.0
                    && number < u64::MAX as f64 =>
            {
                (number as u64, None)
            }
            Some(Decoded::HeapRef(_)) => {
                let Some(index) = self.resolve_timeout_slot(handle)? else {
                    return Ok(());
                };
                match &self.heap[index] {
                    HeapEntry::Timeout { id, generation, .. } => (*id, Some(*generation)),
                    _ => return Ok(()),
                }
            }
            _ => return Ok(()),
        };
        let Some(live_record) = self.timers.get(&id) else {
            return Ok(());
        };
        // A bare number comes from a script, and an internal timeout is not its
        // to cancel. Only the runtime holds that timer's handle.
        if request_generation.is_none()
            && live_record.callback == self.intrinsics.builtins.wait_async_timeout()
        {
            return Ok(());
        }
        if let Some(request_generation) = request_generation
            && live_record.generation != request_generation
        {
            return Ok(());
        }
        let record = self.timers.remove(&id).unwrap();
        self.ready_timers
            .remove(&(record.deadline_ms, record.sequence));
        if let Some(provider) = self.host.timers() {
            provider.cancel(id).map_err(|error| {
                EvalFailure::Runtime(RuntimeErrorKind::TimerProviderFailure {
                    message: error.to_string(),
                })
            })?;
        }
        Ok(())
    }

    fn resolve_timeout_slot(&self, handle: Value) -> Result<Option<usize>, EvalFailure> {
        let mut current = handle;
        loop {
            let Some(Decoded::HeapRef(_)) = current.decode() else {
                return Ok(None);
            };
            let Some(index) = self.runtime_slot(current).map_err(EvalFailure::Runtime)? else {
                return Ok(None);
            };
            match &self.heap[index] {
                HeapEntry::Timeout { .. } => return Ok(Some(index)),
                HeapEntry::Proxy { record } => match record.live_target() {
                    Some(target) => current = target,
                    None => {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "operation on revoked Proxy",
                        }));
                    }
                },
                _ => return Ok(None),
            }
        }
    }

    pub(crate) fn set_timeout_ref(
        &mut self,
        handle: Value,
        refed: bool,
    ) -> Result<(), EvalFailure> {
        let Some(index) = self.resolve_timeout_slot(handle)? else {
            return Ok(());
        };
        let ref_key = self.intrinsics.builtins.timeout_ref_key();
        let Self {
            heap,
            shapes,
            timers,
            ..
        } = self;
        let (id, generation) = match &mut heap[index] {
            HeapEntry::Timeout {
                id,
                generation,
                properties,
                ..
            } => {
                if let Some(key) = ref_key {
                    if let Some(Property::Data { value, .. }) = properties.get_mut(shapes, &key) {
                        *value = Value::boolean(refed);
                    } else {
                        properties.insert(
                            shapes,
                            key,
                            Property::Data {
                                value: Value::boolean(refed),
                                writable: true,
                                enumerable: false,
                                configurable: false,
                            },
                        );
                    }
                }
                (*id, *generation)
            }
            _ => return Ok(()),
        };
        if let Some(live_record) = timers.get_mut(&id)
            && live_record.generation == generation
        {
            live_record.refed = refed;
        }
        Ok(())
    }

    pub(crate) fn timeout_has_ref(&self, handle: Value) -> Result<Option<bool>, EvalFailure> {
        let Some(index) = self.resolve_timeout_slot(handle)? else {
            return Ok(None);
        };
        let ref_key = self.intrinsics.builtins.timeout_ref_key();
        match &self.heap[index] {
            HeapEntry::Timeout { properties, .. } => {
                let is_refed = ref_key
                    .as_ref()
                    .and_then(|key| properties.get(&self.shapes, key))
                    .is_none_or(|prop| {
                        !matches!(prop, Property::Data { value, .. } if *value == Value::FALSE)
                    });
                Ok(Some(is_refed))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn poll_timer_expiries(&mut self) -> Result<(), RuntimeErrorKind> {
        let mut wakeups = Vec::new();
        let Some(provider) = self.host.timers() else {
            return Ok(());
        };
        provider.poll_expired(&mut wakeups).map_err(|error| {
            RuntimeErrorKind::TimerProviderFailure {
                message: error.to_string(),
            }
        })?;
        // One live report authorizes every earlier deadline. Collapse a host
        // batch to one watermark instead of rescanning all live timers per report.
        if let Some(wakeup) = wakeups
            .into_iter()
            .filter(|wakeup| self.timers.contains_key(&wakeup.id))
            .max_by_key(|wakeup| wakeup.deadline_ms)
        {
            self.promote_timer_wakeup(wakeup);
        }
        Ok(())
    }

    pub(super) fn promote_timer_wakeup(&mut self, wakeup: TimerWakeup) {
        // Unknown IDs are stale cancellation races and carry no authority to
        // advance the watermark.
        if !self.timers.contains_key(&wakeup.id) {
            return;
        }
        let watermark = self.timer_watermark.map_or(wakeup.deadline_ms, |current| {
            current.max(wakeup.deadline_ms)
        });
        self.timer_watermark = Some(watermark);
        for timer in self.timers.values() {
            if timer.deadline_ms <= watermark {
                self.ready_timers
                    .insert((timer.deadline_ms, timer.sequence));
            }
        }
    }

    /// Runs queued microtasks in FIFO order until the queue is empty.
    ///
    /// Jobs queued by another job run in the same checkpoint. Promise callback
    /// throws settle their derived promises. Throws from `queueMicrotask`
    /// callbacks are returned in [`MicrotaskDrain::uncaught`].
    pub fn drain_microtasks(&mut self) -> Result<MicrotaskDrain, RuntimeError> {
        self.drain_microtasks_core(MicrotaskExceptionPolicy::CollectAndContinue)
    }

    /// Automatic drain for the event loop: the first uncaught `queueMicrotask`
    /// callback exception stops the checkpoint and becomes
    /// [`RuntimeErrorKind::UncaughtThrow`], leaving later jobs queued. All
    /// other semantics match the public manual checkpoint.
    pub(super) fn drain_microtasks_automatic(&mut self) -> Result<(), RuntimeError> {
        let report = self.drain_microtasks_core(MicrotaskExceptionPolicy::StopAtFirst)?;
        let Some(exception) = report.uncaught.into_iter().next() else {
            return Ok(());
        };
        Err(self.checkpoint_error(RuntimeErrorKind::UncaughtThrow {
            value: exception.value,
            origin: exception.origin,
            constructor_name: None,
            message: None,
        }))
    }

    /// Shared microtask checkpoint. Both drains share the reentry guard,
    /// fuel-before-pop charging, FIFO execution, Promise reaction semantics,
    /// fatal-error propagation, and flag cleanup. Manual drains collect every
    /// callback exception and continue; automatic drains stop after the first,
    /// leaving the rest of the queue untouched. The exceptionless path performs
    /// no allocation.
    pub(super) fn drain_microtasks_core(
        &mut self,
        exception_policy: MicrotaskExceptionPolicy,
    ) -> Result<MicrotaskDrain, RuntimeError> {
        if self.microtask_drain_active {
            return Err(self.checkpoint_error(RuntimeErrorKind::MicrotaskDrainReentry));
        }
        self.microtask_drain_active = true;
        let result = (|| {
            let mut report = MicrotaskDrain::default();
            'checkpoint: loop {
                while self.next_tick_queue.front().is_some() {
                    self.consume_fuel(1)
                        .map_err(|kind| self.checkpoint_error(kind))?;
                    self.collect_if_pending();
                    let (callback, arguments, context) = self
                        .next_tick_queue
                        .pop_front()
                        .expect("the queued nextTick callback remains present after fuel charging");
                    self.refund_machine(next_tick_entry_bytes(arguments.len()));
                    report.executed = report.executed.saturating_add(1);
                    let mut roots = Vec::with_capacity(arguments.len().saturating_add(2));
                    roots.push(callback);
                    roots.extend_from_slice(&arguments);
                    if let Some(ctx) = context {
                        roots.push(ctx);
                    }
                    let mark = self.hold_temporaries(&roots);
                    let tick_result = self.with_active_context(context, |machine| {
                        machine.execute_next_tick_callback(callback, &arguments)
                    });
                    self.release_temporaries(mark);
                    self.clear_kept_alive_for_job();
                    let Some(exception) =
                        tick_result.map_err(|kind| self.checkpoint_error(kind))?
                    else {
                        continue;
                    };
                    report.uncaught.try_reserve(1).map_err(|_| {
                        self.checkpoint_error(RuntimeErrorKind::HeapByteLimitExceeded {
                            limit: self.limits.max_heap_bytes,
                        })
                    })?;
                    report.uncaught.push(exception);
                    if exception_policy == MicrotaskExceptionPolicy::StopAtFirst {
                        break 'checkpoint;
                    }
                }
                loop {
                    self.schedule_finalization_cleanup_jobs()
                        .map_err(|kind| self.checkpoint_error(kind))?;
                    if self.microtasks.front().is_none() {
                        break;
                    }
                    self.consume_fuel(1)
                        .map_err(|kind| self.checkpoint_error(kind))?;
                    self.collect_if_pending();
                    let queued = self
                        .microtasks
                        .pop_front()
                        .expect("the queued microtask remains present after fuel charging");
                    self.refund_machine(queued.retained_bytes);
                    report.executed = report.executed.saturating_add(1);
                    let is_finalization_cleanup =
                        matches!(&queued.job, MicrotaskJob::FinalizationCleanup { .. });
                    self.running_jobs.push(queued.job.clone());
                    let job_result = self.execute_microtask_job(queued.job);
                    self.running_jobs.pop();
                    self.clear_kept_alive_for_job();
                    let Some(exception) = job_result.map_err(|kind| self.checkpoint_error(kind))?
                    else {
                        continue;
                    };
                    report.uncaught.try_reserve(1).map_err(|_| {
                        self.checkpoint_error(RuntimeErrorKind::HeapByteLimitExceeded {
                            limit: self.limits.max_heap_bytes,
                        })
                    })?;
                    report.uncaught.push(exception);
                    if is_finalization_cleanup
                        || exception_policy == MicrotaskExceptionPolicy::StopAtFirst
                    {
                        break 'checkpoint;
                    }
                }
                if self.next_tick_queue.is_empty() {
                    break;
                }
            }
            Ok(report)
        })();
        self.microtask_drain_active = false;
        result
    }

    pub(super) fn checkpoint_error(&self, kind: RuntimeErrorKind) -> RuntimeError {
        let function = self.module.entry();
        let instruction = self.module.functions()[function.get() as usize]
            .code()
            .first()
            .copied()
            .unwrap_or(Instruction::Halt);
        RuntimeError {
            kind,
            function,
            pc: Pc::new(0),
            source: RuntimeSource {
                function_name: None,
                instruction,
            },
        }
    }

    /// Runs one popped microtask job. Promise reaction and thenable jobs
    /// settle their derived promises and never surface a callback exception;
    /// a `queueMicrotask` callback throw is classified and returned for the
    /// checkpoint to collect or stop on.
    pub(super) fn execute_microtask_job(
        &mut self,
        job: MicrotaskJob,
    ) -> Result<Option<CallbackException>, RuntimeErrorKind> {
        match job {
            MicrotaskJob::Reaction {
                reaction,
                value,
                origin,
            } => {
                let context = reaction.context();
                self.with_active_context(context, |machine| {
                    machine.execute_promise_reaction(reaction, value, origin)
                })
                .map(|()| None)
            }
            MicrotaskJob::Thenable {
                promise,
                thenable,
                then,
                context,
            } => self
                .with_active_context(context, |machine| {
                    machine.execute_thenable_job(promise, thenable, then)
                })
                .map(|()| None),
            MicrotaskJob::Callback { callback, context } => self
                .with_active_context(context, |machine| {
                    machine.execute_callback_microtask(callback)
                }),
            MicrotaskJob::FinalizationCleanup { registry, context } => self
                .with_active_context(context, |machine| {
                    machine.execute_finalization_cleanup_job(registry)
                }),
        }
    }

    pub(super) fn with_active_context<T>(
        &mut self,
        context: Option<Value>,
        operation: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let previous = std::mem::replace(&mut self.context_global, context);
        let result = operation(self);
        self.context_global = previous;
        result
    }

    pub(super) fn execute_next_tick_callback(
        &mut self,
        callback: Value,
        arguments: &[Value],
    ) -> Result<Option<CallbackException>, RuntimeErrorKind> {
        match self.call_value(callback, Value::UNDEFINED, arguments) {
            Ok(_) => Ok(None),
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Err(failure) => {
                let (value, origin) =
                    self.promise_rejection_value(failure)
                        .map_err(|failure| match failure {
                            EvalFailure::Runtime(kind) => kind,
                            _ => RuntimeErrorKind::InvalidValue { value: callback },
                        })?;
                Ok(Some(CallbackException { value, origin }))
            }
        }
    }

    pub(super) fn execute_callback_microtask(
        &mut self,
        callback: Value,
    ) -> Result<Option<CallbackException>, RuntimeErrorKind> {
        match self.call_value(callback, Value::UNDEFINED, &[]) {
            Ok(_) => Ok(None),
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Err(failure) => {
                let (value, origin) =
                    self.promise_rejection_value(failure)
                        .map_err(|failure| match failure {
                            EvalFailure::Runtime(kind) => kind,
                            _ => RuntimeErrorKind::InvalidValue { value: callback },
                        })?;
                Ok(Some(CallbackException { value, origin }))
            }
        }
    }

    pub(super) fn execute_thenable_job(
        &mut self,
        promise: Value,
        thenable: Value,
        then: Value,
    ) -> Result<(), RuntimeErrorKind> {
        let record = self
            .create_promise_resolver(promise)
            .map_err(|failure| match failure {
                EvalFailure::Runtime(kind) => kind,
                _ => RuntimeErrorKind::InvalidValue { value: promise },
            })?;
        let (resolve_target, reject_target) = self.intrinsics.builtins.promise_resolver_targets();
        let resolve = self
            .create_promise_resolver_function(resolve_target, record)
            .map_err(|failure| match failure {
                EvalFailure::Runtime(kind) => kind,
                _ => RuntimeErrorKind::InvalidValue { value: record },
            })?;
        let reject = self
            .create_promise_resolver_function(reject_target, record)
            .map_err(|failure| match failure {
                EvalFailure::Runtime(kind) => kind,
                _ => RuntimeErrorKind::InvalidValue { value: record },
            })?;
        match self.call_value(then, thenable, &[resolve, reject]) {
            Ok(_) => Ok(()),
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Err(failure) => self
                .reject_promise_resolver_failure(record, failure)
                .map_err(|failure| match failure {
                    EvalFailure::Runtime(kind) => kind,
                    _ => RuntimeErrorKind::InvalidValue { value: record },
                }),
        }
    }
}
