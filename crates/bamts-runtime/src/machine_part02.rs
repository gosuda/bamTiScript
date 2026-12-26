use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn execute_promise_reaction(
        &mut self,
        reaction: PromiseReaction,
        value: Value,
        origin: ThrowOrigin,
    ) -> Result<(), RuntimeErrorKind> {
        match reaction {
            PromiseReaction::Fulfilled {
                handler, derived, ..
            } => self.execute_promise_handler(
                handler,
                derived,
                value,
                origin,
                PromiseCompletion::Fulfilled,
            ),
            PromiseReaction::Rejected {
                handler, derived, ..
            } => self.execute_promise_handler(
                handler,
                derived,
                value,
                origin,
                PromiseCompletion::Rejected,
            ),
            PromiseReaction::AsyncFulfill { activation, .. } => {
                crate::vm::generator_async::resume_async_function(
                    self,
                    activation,
                    crate::vm::generator_async::AwaitSettlement::Fulfilled(value),
                )
            }
            PromiseReaction::AsyncReject { activation, .. } => {
                crate::vm::generator_async::resume_async_function(
                    self,
                    activation,
                    crate::vm::generator_async::AwaitSettlement::Rejected {
                        reason: value,
                        origin,
                    },
                )
            }
            PromiseReaction::AsyncGeneratorFulfill { generator, .. } => {
                self.resume_async_generator(generator, value, None)
            }
            PromiseReaction::AsyncGeneratorReject { generator, .. } => {
                self.resume_async_generator(generator, value, Some(origin))
            }
            PromiseReaction::ModuleDepFulfill { parent, .. } => {
                self.on_module_dep_fulfilled(parent)
            }
            PromiseReaction::ModuleDepReject { parent, .. } => {
                self.on_module_dep_rejected(parent, value, origin)
            }
            PromiseReaction::AsyncFromSyncFulfill { derived, done, .. } => {
                match self.iterator_result(value, done) {
                    Ok(result) => self.fulfill_promise(derived, result),
                    Err(EvalFailure::Runtime(kind)) => Err(kind),
                    Err(failure) => {
                        self.reject_promise_failure(derived, failure)
                            .map_err(|failure| match failure {
                                EvalFailure::Runtime(kind) => kind,
                                _ => RuntimeErrorKind::InvalidValue { value: derived },
                            })
                    }
                }
            }
            PromiseReaction::AsyncFromSyncReject {
                derived,
                sync_iterator,
                ..
            } => {
                self.close_protocol_iterator_preserving_abrupt(sync_iterator)?;
                self.reject_promise(derived, value, origin)
            }
            PromiseReaction::AsyncDisposeStep {
                stack,
                pending_error,
                capability,
                rejected,
                ..
            } => {
                let settled_error = rejected.then_some(value);
                match self.continue_async_disposal(stack, pending_error, settled_error, capability)
                {
                    Ok(()) => Ok(()),
                    Err(EvalFailure::Runtime(kind)) => Err(kind),
                    Err(failure) => {
                        self.reject_promise_failure(capability, failure)
                            .map_err(|failure| match failure {
                                EvalFailure::Runtime(kind) => kind,
                                _ => RuntimeErrorKind::InvalidValue { value: capability },
                            })
                    }
                }
            }
            PromiseReaction::DynamicImportFulfill {
                promise, target, ..
            } => {
                let namespace = self
                    .module_namespace(target, target)
                    .map_err(|error| error.kind)?;
                self.resolve_promise(promise, namespace)
            }
            PromiseReaction::DynamicImportReject { promise, .. } => {
                self.reject_promise(promise, value, origin)
            }
        }
    }

    pub(super) fn execute_promise_handler(
        &mut self,
        handler: Value,
        derived: Value,
        value: Value,
        origin: ThrowOrigin,
        completion: PromiseCompletion,
    ) -> Result<(), RuntimeErrorKind> {
        if !self.is_callable(handler).map_err(|failure| match failure {
            EvalFailure::Runtime(kind) => kind,
            _ => RuntimeErrorKind::InvalidValue { value: handler },
        })? {
            return match completion {
                PromiseCompletion::Fulfilled => self.resolve_promise(derived, value),
                PromiseCompletion::Rejected => self.reject_promise(derived, value, origin),
            };
        }
        match self.call_value(handler, Value::UNDEFINED, &[value]) {
            Ok(result) => self.resolve_promise(derived, result),
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Err(failure) => self
                .reject_promise_failure(derived, failure)
                .map_err(|failure| match failure {
                    EvalFailure::Runtime(kind) => kind,
                    _ => RuntimeErrorKind::InvalidValue { value: derived },
                }),
        }
    }

    /// Counts down one fulfilled static dependency of an async-pending
    /// module. At zero the parent entry starts inline inside this reaction
    /// job; this is ordinary callback-shaped async execution (the same shape
    /// `resume_async` uses), never a nested event-loop checkpoint. A
    /// suspended entry keeps its shared pair in `state`; a settled entry
    /// writes [`ModuleState::Evaluated`] (its pair's Promise was already
    /// settled by `settle_async_step`); a fatal failure aborts the parent
    /// back to [`ModuleState::Unevaluated`] and stays fatal.
    pub(super) fn on_module_dep_fulfilled(
        &mut self,
        parent: ModuleId,
    ) -> Result<(), RuntimeErrorKind> {
        let Some(pair) = self.take_module_async_pending(parent)? else {
            return Ok(());
        };
        match self.start_ready_entry(parent, Some(pair)) {
            ModuleStart::Settled(result) => {
                let step = match result {
                    Ok(execution) => Ok(AsyncStep::Return {
                        value: execution.value,
                        execution: Some(execution),
                    }),
                    Err(error) if matches!(error.kind, RuntimeErrorKind::UncaughtThrow { .. }) => {
                        Ok(AsyncStep::Throw(error))
                    }
                    Err(error) => {
                        self.abort_module_evaluation(parent);
                        return Err(error.kind);
                    }
                };
                self.settle_async_step_rooted(pair.record, pair.promise, step)
                    .map_err(|failure| self.module_eval_failure(parent, failure).kind)
            }
            ModuleStart::Pending(_) => Ok(()),
            ModuleStart::Cached => unreachable!("a started entry is never cached"),
        }
    }

    /// Fails the parent without running its entry: the identical dependency
    /// throw is cached as the parent's stored failure, and the parent's
    /// shared evaluation Promise rejects with the same value.
    pub(super) fn on_module_dep_rejected(
        &mut self,
        parent: ModuleId,
        value: Value,
        origin: ThrowOrigin,
    ) -> Result<(), RuntimeErrorKind> {
        let pending = match &self.registry.modules[parent.get() as usize].state {
            ModuleState::EvaluatingAsync {
                record, promise, ..
            } => ModulePending {
                record: *record,
                promise: *promise,
            },
            // The first rejection already settled or aborted the parent.
            _ => return Ok(()),
        };
        let error = self.program_error(
            parent,
            RuntimeErrorKind::UncaughtThrow {
                value,
                origin,
                constructor_name: None,
                message: None,
            },
        );
        self.store_async_module_completion(pending.record, Some(Err(error.clone())))
            .map_err(|failure| self.module_eval_failure(parent, failure).kind)?;
        self.settle_module_evaluation(parent, Err(error));
        self.reject_promise(pending.promise, value, origin)
    }

    /// Detaches an async-pending module's record/promise pair after
    /// decrementing its dependency count; `None` means a dependency already
    /// rejected the parent or its count has not reached zero.
    pub(super) fn take_module_async_pending(
        &mut self,
        parent: ModuleId,
    ) -> Result<Option<ModulePending>, RuntimeErrorKind> {
        let ModuleState::EvaluatingAsync {
            record,
            promise,
            pending_deps,
        } = &mut self.registry.modules[parent.get() as usize].state
        else {
            // A sibling rejection already settled or aborted the parent.
            return Ok(None);
        };
        *pending_deps -= 1;
        let (record, promise) = (*record, *promise);
        if *pending_deps > 0 {
            return Ok(None);
        }
        Ok(Some(ModulePending { record, promise }))
    }

    /// Attaches the module dependency fulfill/reject pair to a dependency's
    /// evaluation Promise. Mirrors `await_promise`: an already-settled Promise
    /// enqueues the reaction directly at exactly one microtask tick, and the
    /// pending path charges and pushes without re-reading state, so no
    /// check-then-attach window exists.
    pub(super) fn attach_module_reactions(
        &mut self,
        parent: ModuleId,
        promise: Value,
    ) -> Result<(), EvalFailure> {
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
                PromiseReaction::ModuleDepFulfill {
                    parent,
                    context: self.context_global,
                }
            } else {
                PromiseReaction::ModuleDepReject {
                    parent,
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
        fulfill_reactions.push(PromiseReaction::ModuleDepFulfill { parent, context });
        reject_reactions.push(PromiseReaction::ModuleDepReject { parent, context });
        Ok(())
    }

    /// Reports whether a Promise reached a terminal state. Used by the root
    /// drive loop after every full microtask checkpoint and before any timer
    /// wait, so settlement is never observed late.
    pub(super) fn promise_is_settled(&self, promise: Value) -> Result<bool, RuntimeErrorKind> {
        let index = self
            .runtime_slot(promise)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: promise })?;
        match &self.heap[index] {
            HeapEntry::Promise { state, .. } => Ok(!matches!(state, PromiseState::Pending { .. })),
            _ => Err(RuntimeErrorKind::InvalidValue { value: promise }),
        }
    }

    pub(crate) fn enqueue_microtask_callback(
        &mut self,
        callback: Value,
    ) -> Result<(), EvalFailure> {
        self.ensure_microtask_capacity(1)
            .map_err(EvalFailure::Runtime)?;
        self.microtasks
            .push_back(QueuedMicrotask::uncharged(MicrotaskJob::Callback {
                callback,
                context: self.context_global,
            }));
        Ok(())
    }

    pub(crate) fn ensure_microtask_capacity(
        &mut self,
        additional: usize,
    ) -> Result<(), RuntimeErrorKind> {
        if self
            .microtasks
            .len()
            .saturating_add(self.next_tick_queue.len())
            .checked_add(additional)
            .is_none_or(|length| length > self.limits.max_microtasks)
        {
            return Err(RuntimeErrorKind::MicrotaskQueueLimitExceeded {
                limit: self.limits.max_microtasks,
            });
        }
        self.microtasks.try_reserve(additional).map_err(|_| {
            RuntimeErrorKind::HeapByteLimitExceeded {
                limit: self.limits.max_heap_bytes,
            }
        })
    }

    pub(crate) fn create_promise(&mut self) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::Promise {
            state: PromiseState::Pending {
                fulfill_reactions: Vec::new(),
                reject_reactions: Vec::new(),
            },
            properties: PropertyMap::default(),
            prototype: Some(self.intrinsics.builtins.promise_prototype()),
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn create_promise_resolver(&mut self, promise: Value) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::PromiseResolver {
            promise,
            used: false,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn create_promise_resolver_function(
        &mut self,
        target: Value,
        record: Value,
    ) -> Result<Value, EvalFailure> {
        let name = self
            .allocate(HeapEntry::String(EcmaString::encode("")))
            .map_err(EvalFailure::Runtime)?;
        let properties =
            intrinsics::function_properties(&mut self.atoms, &mut self.shapes, 1, name);
        self.allocate(HeapEntry::native_function(
            NativeCallable::Bound(Box::new(BoundCallable {
                target,
                this_value: Value::UNDEFINED,
                arguments: vec![record],
            })),
            properties,
            None,
        ))
        .map_err(EvalFailure::Runtime)
    }

    /// A native function that calls `target` with an undefined receiver and
    /// `arguments` prepended, as `Function.prototype.bind` would build it, but
    /// without looking up or running guest-replaceable `bind`.
    pub(crate) fn bound_native_function(
        &mut self,
        target: Value,
        arguments: Vec<Value>,
        name: &str,
    ) -> Result<Value, EvalFailure> {
        let name = self
            .allocate(HeapEntry::String(EcmaString::encode(name)))
            .map_err(EvalFailure::Runtime)?;
        let properties =
            intrinsics::function_properties(&mut self.atoms, &mut self.shapes, 0, name);
        self.allocate(HeapEntry::native_function(
            NativeCallable::Bound(Box::new(BoundCallable {
                target,
                this_value: Value::UNDEFINED,
                arguments,
            })),
            properties,
            Some(self.intrinsics.function_prototype),
        ))
        .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn resolve_promise_resolver(
        &mut self,
        record: Value,
        value: Value,
    ) -> Result<(), EvalFailure> {
        if let Some(promise) = self.use_promise_resolver(record)? {
            self.resolve_promise(promise, value)
                .map_err(EvalFailure::Runtime)?;
        }
        Ok(())
    }

    pub(crate) fn reject_promise_resolver(
        &mut self,
        record: Value,
        reason: Value,
    ) -> Result<(), EvalFailure> {
        if let Some(promise) = self.use_promise_resolver(record)? {
            self.reject_promise(promise, reason, ThrowOrigin::Bytecode)
                .map_err(EvalFailure::Runtime)?;
        }
        Ok(())
    }

    pub(crate) fn reject_promise_resolver_failure(
        &mut self,
        record: Value,
        failure: EvalFailure,
    ) -> Result<(), EvalFailure> {
        if let Some(promise) = self.use_promise_resolver(record)? {
            self.reject_promise_failure(promise, failure)?;
        }
        Ok(())
    }

    pub(super) fn use_promise_resolver(
        &mut self,
        record: Value,
    ) -> Result<Option<Value>, EvalFailure> {
        let index = self
            .runtime_slot(record)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise resolver",
            }))?;
        let HeapEntry::PromiseResolver { promise, used } = &mut self.heap[index] else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise resolver",
            }));
        };
        if *used {
            return Ok(None);
        }
        *used = true;
        Ok(Some(*promise))
    }

    pub(super) fn charge_promise_reactions(
        &mut self,
        index: usize,
        count: usize,
    ) -> Result<(), EvalFailure> {
        let bytes = std::mem::size_of::<PromiseReaction>()
            .checked_mul(count)
            .ok_or(EvalFailure::Runtime(
                RuntimeErrorKind::HeapByteLimitExceeded {
                    limit: self.limits.max_heap_bytes,
                },
            ))?;
        self.charge_slot(index, bytes).map_err(EvalFailure::Runtime)
    }

    pub(crate) fn promise_then(
        &mut self,
        promise: Value,
        on_fulfilled: Value,
        on_rejected: Value,
    ) -> Result<Value, EvalFailure> {
        let index = self
            .runtime_slot(promise)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.prototype.then",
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
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.prototype.then",
                }));
            }
        };
        let derived = self.create_promise()?;
        if let Some((fulfilled, value, origin)) = settled {
            self.ensure_microtask_capacity(1)
                .map_err(EvalFailure::Runtime)?;
            let reaction = if fulfilled {
                PromiseReaction::Fulfilled {
                    handler: on_fulfilled,
                    derived,
                    context: self.context_global,
                }
            } else {
                PromiseReaction::Rejected {
                    handler: on_rejected,
                    derived,
                    context: self.context_global,
                }
            };
            self.microtasks
                .push_back(QueuedMicrotask::uncharged(MicrotaskJob::Reaction {
                    reaction,
                    value,
                    origin,
                }));
            return Ok(derived);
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
            unreachable!("pending Promise state was checked before derived allocation");
        };
        fulfill_reactions.push(PromiseReaction::Fulfilled {
            handler: on_fulfilled,
            derived,
            context,
        });
        reject_reactions.push(PromiseReaction::Rejected {
            handler: on_rejected,
            derived,
            context,
        });
        Ok(derived)
    }

    pub(crate) fn promise_resolve(&mut self, value: Value) -> Result<Value, EvalFailure> {
        if matches!(self.runtime_slot(value).map_err(EvalFailure::Runtime)?, Some(index) if matches!(self.heap[index], HeapEntry::Promise { .. }))
        {
            return Ok(value);
        }
        let promise = self.create_promise()?;
        self.resolve_promise(promise, value)
            .map_err(EvalFailure::Runtime)?;
        Ok(promise)
    }

    pub(crate) fn promise_all_with_resolve(
        &mut self,
        iterable: Value,
        resolve_method: Value,
        receiver: Value,
        capability_resolve: Value,
        capability_reject: Value,
    ) -> Result<(), EvalFailure> {
        let aggregate = self
            .allocate(HeapEntry::PromiseAll {
                resolve: capability_resolve,
                reject: capability_reject,
                values: Vec::new(),
                remaining: 1,
                settled: false,
            })
            .map_err(EvalFailure::Runtime)?;
        let iterator = match self.create_iterator(iterable, IteratorKind::Sync) {
            Ok(iterator) => iterator,
            Err(failure) => {
                self.mark_promise_all_settled(aggregate)?;
                self.call_promise_reject(capability_reject, failure)?;
                return Ok(());
            }
        };
        loop {
            let value = match self.iterator_next(iterator) {
                Ok((true, _)) => break,
                Ok((false, value)) => value,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            let index = match self.add_promise_all_element(aggregate) {
                Ok(index) => index,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            let element = match self
                .allocate(HeapEntry::PromiseAllElement {
                    aggregate,
                    index,
                    called: false,
                })
                .map_err(EvalFailure::Runtime)
            {
                Ok(element) => element,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            let fulfill_target = self.intrinsics.builtins.promise_all_target();
            let on_fulfilled = match self.create_promise_resolver_function(fulfill_target, element)
            {
                Ok(callback) => callback,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            let resolved = match self.call_value(resolve_method, receiver, &[value]) {
                Ok(resolved) => resolved,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            let then = match self.get_named_property(resolved, "then") {
                Ok(then) => then,
                Err(failure) => {
                    return self.reject_promise_all_abrupt(
                        aggregate,
                        capability_reject,
                        iterator,
                        failure,
                    );
                }
            };
            if let Err(failure) =
                self.call_value(then, resolved, &[on_fulfilled, capability_reject])
            {
                return self.reject_promise_all_abrupt(
                    aggregate,
                    capability_reject,
                    iterator,
                    failure,
                );
            }
        }
        if self.finish_promise_all(aggregate)? {
            let array = self.move_promise_all_values_to_array(aggregate)?;
            if let Err(failure) = self.call_value(capability_resolve, Value::UNDEFINED, &[array]) {
                self.call_promise_reject(capability_reject, failure)?;
            }
        }
        Ok(())
    }

    pub(super) fn reject_promise_all_abrupt(
        &mut self,
        aggregate: Value,
        reject: Value,
        iterator: Value,
        failure: EvalFailure,
    ) -> Result<(), EvalFailure> {
        self.mark_promise_all_settled(aggregate)?;
        if let Err(EvalFailure::Runtime(kind)) = self.close_iterator(iterator) {
            return Err(EvalFailure::Runtime(kind));
        }
        self.call_promise_reject(reject, failure)
    }

    pub(crate) fn iterator_close_target(
        &mut self,
        iterator: Value,
    ) -> Result<Option<Value>, EvalFailure> {
        let Some(index) = self.runtime_slot(iterator).map_err(EvalFailure::Runtime)? else {
            return Ok(None);
        };
        match &self.heap[index] {
            HeapEntry::Iterator {
                state: IteratorState::Protocol { iterator, .. },
            }
            | HeapEntry::AsyncFromSync { iterator, .. } => Ok(Some(*iterator)),
            _ => Ok(None),
        }
    }

    pub(crate) fn close_iterator_raw(
        &mut self,
        iterator: Value,
    ) -> (Result<Value, EvalFailure>, bool) {
        let target = match self.iterator_close_target(iterator) {
            Ok(Some(target)) => target,
            Ok(None) => return (Ok(Value::UNDEFINED), false),
            Err(failure) => return (Err(failure), false),
        };
        let close = match self.get_named_property(target, "return") {
            Ok(close) => close,
            Err(failure) => return (Err(failure), false),
        };
        if matches!(close.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return (Ok(Value::UNDEFINED), false);
        }
        match self.is_callable(close) {
            Ok(true) => (self.call_value(close, target, &[]), true),
            Ok(false) => (
                Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "iterator return method is not callable",
                })),
                false,
            ),
            Err(failure) => (Err(failure), false),
        }
    }

    pub(crate) fn dispose_capture_raw(
        &mut self,
        src: Value,
        hint: DisposeHint,
    ) -> Result<(Value, u32), EvalFailure> {
        if matches!(src.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            return Ok((Value::UNDEFINED, 0));
        }
        if !self.is_object(src) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "disposable resource is not an object",
            }));
        }

        let key = match hint {
            DisposeHint::Sync => {
                self.property_key_from_value(self.intrinsics.builtins.symbol_dispose())?
            }
            DisposeHint::Async => {
                self.property_key_from_value(self.intrinsics.builtins.symbol_async_dispose())?
            }
        };
        let method = self.get_property_key(src, &key)?;
        if !matches!(method.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            if self.is_callable(method)? {
                return Ok((method, 1));
            }
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "disposal method is not callable",
            }));
        }
        if hint == DisposeHint::Sync {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "disposal method is not callable",
            }));
        }

        let key = self.property_key_from_value(self.intrinsics.builtins.symbol_dispose())?;
        let method = self.get_property_key(src, &key)?;
        if self.is_callable(method)? {
            Ok((method, 2))
        } else {
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "disposal method is not callable",
            }))
        }
    }

    /// Object Environment Record `HasBinding` for a `with` binding object.
    ///
    /// Uses the realm-owned `%Symbol.unscopables%` intrinsic (never a user-global
    /// `Symbol` lookup), performs ordinary `Get`s with the correct receivers, and
    /// never caches the unscopables object or its named entry.
    pub(crate) fn with_has_binding(
        &mut self,
        object: Value,
        key: Value,
    ) -> Result<bool, EvalFailure> {
        let key = self.property_key_from_value(key)?;
        if !self.internal_has_property(object, &key)? {
            return Ok(false);
        }
        let unscopables_key =
            self.property_key_from_value(self.intrinsics.builtins.symbol_unscopables())?;
        let unscopables = self.get_property_key(object, &unscopables_key)?;
        if !self.is_object(unscopables) {
            return Ok(true);
        }
        let blocked = self.get_property_key(unscopables, &key)?;
        Ok(!self.truthy(blocked))
    }

    pub(crate) fn make_suppressed_error(
        &mut self,
        error: Value,
        suppressed: Value,
    ) -> Result<Value, EvalFailure> {
        let id = self
            .intrinsics
            .builtins
            .id_named("SuppressedError")
            .expect("SuppressedError builtin installs first");
        let mut properties = PropertyMap::default();
        for (name, value) in [("error", error), ("suppressed", suppressed)] {
            let atom = self.intern_str(name);
            properties.insert(
                &mut self.shapes,
                PropertyKey::Named(atom),
                Property::Data {
                    value,
                    writable: true,
                    enumerable: false,
                    configurable: true,
                },
            );
        }
        properties.insert(
            &mut self.shapes,
            self.intrinsics.builtins.error_brand_key(),
            error_brand(),
        );
        self.allocate(HeapEntry::Object {
            properties,
            prototype: Some(self.intrinsics.error_prototype(id)),
            boxed_primitive: None,
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(super) fn close_iterator(&mut self, iterator: Value) -> Result<(), EvalFailure> {
        let (result, _) = self.close_iterator_raw(iterator);
        result.map(|_| ())
    }

    pub(super) fn close_protocol_iterator(&mut self, iterator: Value) -> Result<(), EvalFailure> {
        let close = self.get_named_property(iterator, "return")?;
        if self.is_callable(close)? {
            let _ = self.call_value(close, iterator, &[])?;
        }
        Ok(())
    }

    /// A user's close throw cannot replace an existing abrupt completion.
    /// Engine failures remain fatal because execution cannot resume safely.
    pub(super) fn close_protocol_iterator_preserving_abrupt(
        &mut self,
        iterator: Value,
    ) -> Result<(), RuntimeErrorKind> {
        match self.close_protocol_iterator(iterator) {
            Err(EvalFailure::Runtime(kind)) => Err(kind),
            Ok(())
            | Err(
                EvalFailure::Throw(_)
                | EvalFailure::ThrowValue(_)
                | EvalFailure::ThrowValueOrigin { .. },
            ) => Ok(()),
        }
    }

    pub(super) fn mark_promise_all_settled(
        &mut self,
        aggregate: Value,
    ) -> Result<bool, EvalFailure> {
        let index = self
            .runtime_slot(aggregate)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        let HeapEntry::PromiseAll { settled, .. } = &mut self.heap[index] else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }));
        };
        let changed = !*settled;
        *settled = true;
        Ok(changed)
    }

    pub(super) fn add_promise_all_element(
        &mut self,
        aggregate: Value,
    ) -> Result<usize, EvalFailure> {
        let index = self
            .runtime_slot(aggregate)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        let next_remaining = match &self.heap[index] {
            HeapEntry::PromiseAll {
                remaining,
                settled: false,
                ..
            } => remaining.checked_add(1).ok_or(EvalFailure::Runtime(
                RuntimeErrorKind::HeapByteLimitExceeded {
                    limit: self.limits.max_heap_bytes,
                },
            ))?,
            HeapEntry::PromiseAll { .. } => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.all target",
                }));
            }
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.all target",
                }));
            }
        };
        self.ensure_allocation_capacity(0, std::mem::size_of::<Value>())
            .map_err(EvalFailure::Runtime)?;
        let HeapEntry::PromiseAll { values, .. } = &mut self.heap[index] else {
            unreachable!("Promise.all aggregate was checked before reserving value storage");
        };
        values.try_reserve(1).map_err(|_| {
            EvalFailure::Runtime(RuntimeErrorKind::HeapByteLimitExceeded {
                limit: self.limits.max_heap_bytes,
            })
        })?;
        self.charge_slot(index, std::mem::size_of::<Value>())
            .map_err(EvalFailure::Runtime)?;
        let HeapEntry::PromiseAll {
            values, remaining, ..
        } = &mut self.heap[index]
        else {
            unreachable!("Promise.all aggregate was checked before its heap charge");
        };
        let index = values.len();
        values.push(Value::UNDEFINED);
        *remaining = next_remaining;
        Ok(index)
    }

    pub(super) fn finish_promise_all(&mut self, aggregate: Value) -> Result<bool, EvalFailure> {
        let index = self
            .runtime_slot(aggregate)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        let HeapEntry::PromiseAll {
            remaining, settled, ..
        } = &mut self.heap[index]
        else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }));
        };
        if *settled {
            return Ok(false);
        }
        *remaining -= 1;
        if *remaining != 0 {
            return Ok(false);
        }
        *settled = true;
        Ok(true)
    }

    pub(super) fn move_promise_all_values_to_array(
        &mut self,
        aggregate: Value,
    ) -> Result<Value, EvalFailure> {
        let aggregate_index = self
            .runtime_slot(aggregate)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        if !matches!(self.heap[aggregate_index], HeapEntry::PromiseAll { .. }) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }));
        }
        let array = self.create_array(Vec::new())?;
        let array_index = self
            .runtime_slot(array)
            .map_err(EvalFailure::Runtime)?
            .expect("new runtime array has a runtime slot");
        let values = match &mut self.heap[aggregate_index] {
            HeapEntry::PromiseAll { values, .. } => std::mem::take(values),
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.all target",
                }));
            }
        };
        let bytes = values.len().saturating_mul(std::mem::size_of::<Value>());
        self.replace_element_vector(array_index, values);
        self.transfer_slot_charge(aggregate_index, array_index, bytes);
        Ok(array)
    }

    pub(crate) fn resolve_promise_all_element(
        &mut self,
        element: Value,
        value: Value,
    ) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(element)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        let (aggregate, output_index) = {
            let HeapEntry::PromiseAllElement {
                aggregate,
                index: output_index,
                called,
            } = &mut self.heap[index]
            else {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.all target",
                }));
            };
            if *called {
                return Ok(());
            }
            *called = true;
            (*aggregate, *output_index)
        };
        let aggregate_index = self
            .runtime_slot(aggregate)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Promise.all target",
            }))?;
        let (resolve, completed) = {
            let HeapEntry::PromiseAll {
                resolve,
                values,
                remaining,
                settled,
                ..
            } = &mut self.heap[aggregate_index]
            else {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Promise.all target",
                }));
            };
            if *settled {
                return Ok(());
            }
            values[output_index] = value;
            *remaining -= 1;
            let completed = *remaining == 0;
            if completed {
                *settled = true;
            }
            (*resolve, completed)
        };
        if completed {
            let array = self.move_promise_all_values_to_array(aggregate)?;
            let _ = self.call_value(resolve, Value::UNDEFINED, &[array])?;
        }
        Ok(())
    }

    pub(super) fn create_array(&mut self, elements: Vec<Value>) -> Result<Value, EvalFailure> {
        self.allocate(HeapEntry::Array {
            kind: ArrayElementKind::for_elements(&elements),
            elements,
            properties: PropertyMap::default(),
            prototype: Some(self.intrinsics.array_prototype),
            extensible: true,
            length_writable: true,
        })
        .map_err(EvalFailure::Runtime)
    }

    pub(super) fn resolve_promise(
        &mut self,
        promise: Value,
        value: Value,
    ) -> Result<(), RuntimeErrorKind> {
        if promise == value {
            return self
                .reject_promise_failure(
                    promise,
                    EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "Promise cannot resolve itself",
                    }),
                )
                .map_err(|failure| match failure {
                    EvalFailure::Runtime(kind) => kind,
                    _ => RuntimeErrorKind::InvalidValue { value: promise },
                });
        }
        if !self.is_object(value) {
            return self.fulfill_promise(promise, value);
        }
        let then = match self.get_named_property(value, "then") {
            Ok(then) => then,
            Err(EvalFailure::Runtime(kind)) => return Err(kind),
            Err(failure) => {
                return self.reject_promise_failure(promise, failure).map_err(
                    |failure| match failure {
                        EvalFailure::Runtime(kind) => kind,
                        _ => RuntimeErrorKind::InvalidValue { value: promise },
                    },
                );
            }
        };
        if !self.is_callable(then).map_err(|failure| match failure {
            EvalFailure::Runtime(kind) => kind,
            _ => RuntimeErrorKind::InvalidValue { value: then },
        })? {
            return self.fulfill_promise(promise, value);
        }
        self.ensure_microtask_capacity(1)?;
        self.microtasks
            .push_back(QueuedMicrotask::uncharged(MicrotaskJob::Thenable {
                promise,
                thenable: value,
                then,
                context: self.context_global,
            }));
        Ok(())
    }
}
