use super::*;

impl<'a, H: Host> Machine<'a, H> {
    /// Rejects `promise` with `reason`. Lazy engine-origin reasons
    /// (`UNDEFINED` + non-Bytecode origin) are materialized once here into a
    /// realm-intrinsic Error before settlement, so every rejection path
    /// (async functions, async generators, incompatible receivers, failed
    /// imports, reaction forwarding) stores an observable error object.
    /// Already-materialized and Bytecode-origin reasons retain identity.
    /// Already-settled promises are no-ops and do not allocate a reason.
    pub(super) fn reject_promise(
        &mut self,
        promise: Value,
        reason: Value,
        origin: ThrowOrigin,
    ) -> Result<(), RuntimeErrorKind> {
        if catch_value_needs_materialization(reason, origin) {
            let index = self
                .runtime_slot(promise)?
                .ok_or(RuntimeErrorKind::InvalidValue { value: promise })?;
            match &self.heap[index] {
                HeapEntry::Promise {
                    state: PromiseState::Pending { .. },
                    ..
                } => {}
                HeapEntry::Promise { .. } => return Ok(()),
                _ => return Err(RuntimeErrorKind::InvalidValue { value: promise }),
            }
            let reason = self.materialize_engine_origin(origin)?;
            return self.settle_promise(promise, PromiseState::Rejected { reason, origin });
        }
        self.settle_promise(promise, PromiseState::Rejected { reason, origin })
    }

    pub(super) fn fulfill_promise(
        &mut self,
        promise: Value,
        value: Value,
    ) -> Result<(), RuntimeErrorKind> {
        self.settle_promise(promise, PromiseState::Fulfilled { value })
    }

    pub(super) fn settle_promise(
        &mut self,
        promise: Value,
        terminal: PromiseState,
    ) -> Result<(), RuntimeErrorKind> {
        let index = self
            .runtime_slot(promise)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: promise })?;
        let (reaction_count, pending_charge) = match &self.heap[index] {
            HeapEntry::Promise {
                state:
                    PromiseState::Pending {
                        fulfill_reactions,
                        reject_reactions,
                    },
                ..
            } => {
                let reaction_count = match &terminal {
                    PromiseState::Fulfilled { .. } => fulfill_reactions.len(),
                    PromiseState::Rejected { .. } => reject_reactions.len(),
                    PromiseState::Pending { .. } => unreachable!("Promise settlement is terminal"),
                };
                let pending_count = fulfill_reactions
                    .len()
                    .saturating_add(reject_reactions.len());
                (
                    reaction_count,
                    pending_count.saturating_mul(std::mem::size_of::<PromiseReaction>()),
                )
            }
            HeapEntry::Promise { .. } => return Ok(()),
            _ => return Err(RuntimeErrorKind::InvalidValue { value: promise }),
        };
        self.ensure_microtask_capacity(reaction_count)?;
        let reactions = match &mut self.heap[index] {
            HeapEntry::Promise { state, .. } => {
                let reactions = match state {
                    PromiseState::Pending {
                        fulfill_reactions,
                        reject_reactions,
                    } => match &terminal {
                        PromiseState::Fulfilled { .. } => std::mem::take(fulfill_reactions),
                        PromiseState::Rejected { .. } => std::mem::take(reject_reactions),
                        PromiseState::Pending { .. } => {
                            unreachable!("Promise settlement is terminal")
                        }
                    },
                    _ => return Ok(()),
                };
                *state = terminal.clone();
                reactions
            }
            _ => return Err(RuntimeErrorKind::InvalidValue { value: promise }),
        };
        let (value, origin) = match terminal {
            PromiseState::Fulfilled { value } => (value, ThrowOrigin::Bytecode),
            PromiseState::Rejected { reason, origin } => (reason, origin),
            PromiseState::Pending { .. } => unreachable!("Promise settlement is terminal"),
        };
        let queued_charge = reactions
            .len()
            .saturating_mul(std::mem::size_of::<PromiseReaction>());
        self.transfer_slot_to_machine(index, queued_charge);
        self.refund_slot(index, pending_charge.saturating_sub(queued_charge));
        for reaction in reactions {
            self.microtasks.push_back(QueuedMicrotask {
                job: MicrotaskJob::Reaction {
                    reaction,
                    value,
                    origin,
                },
                retained_bytes: std::mem::size_of::<PromiseReaction>(),
            });
        }
        Ok(())
    }

    pub(super) fn reject_promise_failure(
        &mut self,
        promise: Value,
        failure: EvalFailure,
    ) -> Result<(), EvalFailure> {
        let (reason, origin) = self.promise_rejection_value(failure)?;
        self.reject_promise(promise, reason, origin)
            .map_err(EvalFailure::Runtime)
    }

    pub(super) fn call_promise_reject(
        &mut self,
        reject: Value,
        failure: EvalFailure,
    ) -> Result<(), EvalFailure> {
        let (reason, _) = self.promise_rejection_value(failure)?;
        let _ = self.call_value(reject, Value::UNDEFINED, &[reason])?;
        Ok(())
    }

    pub(super) fn promise_rejection_value(
        &mut self,
        failure: EvalFailure,
    ) -> Result<(Value, ThrowOrigin), EvalFailure> {
        match failure {
            EvalFailure::ThrowValue(value) => Ok((value, ThrowOrigin::Bytecode)),
            EvalFailure::ThrowValueOrigin { value, origin } => Ok((value, origin)),
            EvalFailure::Throw(ThrowOrigin::Bytecode) => {
                Ok((Value::UNDEFINED, ThrowOrigin::Bytecode))
            }
            EvalFailure::Throw(origin) => {
                let value = self
                    .materialize_engine_origin(origin)
                    .map_err(EvalFailure::Runtime)?;
                Ok((value, origin))
            }
            EvalFailure::Runtime(kind) => Err(EvalFailure::Runtime(kind)),
        }
    }

    /// Builds a realm error object for a non-bytecode engine throw origin via
    /// installed error-constructor intrinsics (not user-global lookup).
    pub(crate) fn materialize_engine_origin(
        &mut self,
        origin: ThrowOrigin,
    ) -> Result<Value, RuntimeErrorKind> {
        let (name, message) = match origin {
            ThrowOrigin::TypeError { operation } => ("TypeError", operation),
            ThrowOrigin::RangeError { operation } => ("RangeError", operation),
            ThrowOrigin::ReferenceError { operation } => ("ReferenceError", operation),
            ThrowOrigin::UriError { operation } => ("URIError", operation),
            ThrowOrigin::Bytecode => {
                unreachable!("bytecode throws retain their original value")
            }
        };
        let id = self
            .intrinsics
            .builtins
            .id_named(name)
            .expect("error constructor is installed");
        match self.throw_error(id, EcmaString::encode(message)) {
            EvalFailure::ThrowValue(value) => Ok(value),
            EvalFailure::Runtime(kind) => Err(kind),
            _ => unreachable!("error materialization returns a thrown value"),
        }
    }

    /// Populates the `message` field of a [`RuntimeErrorKind::UncaughtThrow`],
    /// and its `constructor_name` field when the throw originated from guest
    /// bytecode ([`ThrowOrigin::Bytecode`]). Engine-originated throws
    /// (`TypeError`, `RangeError`, etc.) already name their constructor in
    /// the [`ThrowOrigin`] variant and are left as `None`.
    ///
    /// This must be called at every public boundary where an `UncaughtThrow`
    /// error crosses into code that no longer has access to the machine
    /// heap — the interpreter entry point and the native engine's
    /// `run`/`run_linked` methods.
    pub(crate) fn enrich_uncaught_throw(&mut self, error: &mut RuntimeError) {
        let RuntimeErrorKind::UncaughtThrow {
            value,
            origin,
            constructor_name,
            message,
        } = &mut error.kind
        else {
            return;
        };
        if message.is_none() {
            *message = match origin {
                ThrowOrigin::ReferenceError {
                    operation: "global is not defined",
                } => self.missing_global.as_ref().map(|name| {
                    EcmaString::encode(&format!("{} is not defined", name.to_utf8_lossy()))
                }),
                _ => self.resolve_thrown_message(*value),
            };
        }
        if *origin != ThrowOrigin::Bytecode {
            return;
        }
        if constructor_name.is_some() {
            return;
        }
        *constructor_name = self.resolve_thrown_constructor_name(*value).unwrap_or(None);
    }

    pub(super) fn program(&self) -> &Program<Verified> {
        self.program
            .expect("module registry operations require a whole program")
    }

    pub(super) fn module_code(&self, module: ModuleId) -> &Module<Verified> {
        let index = module.get() as usize;
        if index >= self.dynamic_base {
            return &self.dynamic[index - self.dynamic_base].program.modules()[0].code;
        }
        match self.program {
            Some(program) => {
                &program
                    .module(module)
                    .expect("verified module id remains in bounds")
                    .code
            }
            None => self.module,
        }
    }

    pub(super) fn program_module(&self, module: ModuleId) -> &ProgramModule<Verified> {
        let index = module.get() as usize;
        if index >= self.dynamic_base {
            return &self.dynamic[index - self.dynamic_base].program.modules()[0];
        }
        self.program
            .and_then(|program| program.module(module))
            .expect("verified module id remains in bounds")
    }

    /// Validates host-provided code against this machine's classic-script realm.
    pub(super) fn validate_dynamic_script(program: &Program<Verified>) -> Result<(), &'static str> {
        if program.modules().len() != 1 {
            return Err("script program must contain exactly one module");
        }
        if program.entry() != ModuleId::new(0) {
            return Err("script program entry must be module zero");
        }
        let module = &program.modules()[0];
        if !module.edges.is_empty() || !module.bindings.is_empty() || !module.exports.is_empty() {
            return Err("script program must not contain linkage metadata");
        }
        if module
            .code
            .functions()
            .iter()
            .flat_map(|function| function.code())
            .any(|instruction| {
                matches!(
                    instruction,
                    Instruction::Import { .. } | Instruction::Export { .. }
                )
            })
        {
            return Err("script program must not contain import or export instructions");
        }
        Ok(())
    }

    pub(super) fn script_heap_cost(program: &Program<Verified>) -> usize {
        const MODULE_BYTES: usize = 64;
        const FUNCTION_BYTES: usize = 32;
        program.modules().iter().fold(0usize, |total, module| {
            let constant_bytes = module
                .code
                .constants()
                .iter()
                .fold(0usize, |bytes, constant| {
                    let payload = match constant {
                        Constant::String(text) => text.len_units().saturating_mul(2),
                        Constant::BigInt(value) => value.as_str().len(),
                        Constant::Number(_)
                        | Constant::Int32(_)
                        | Constant::Boolean(_)
                        | Constant::Null
                        | Constant::Undefined => 0,
                    };
                    bytes
                        .saturating_add(std::mem::size_of::<Constant>())
                        .saturating_add(payload)
                });
            let function_bytes =
                module
                    .code
                    .functions()
                    .iter()
                    .fold(0usize, |bytes, function| {
                        bytes
                            .saturating_add(FUNCTION_BYTES)
                            .saturating_add(
                                function
                                    .code()
                                    .len()
                                    .saturating_mul(std::mem::size_of::<Instruction>()),
                            )
                            .saturating_add(function.handlers().len().saturating_mul(
                                std::mem::size_of::<bamts_bytecode::ExceptionHandler>(),
                            ))
                    });
            total
                .saturating_add(MODULE_BYTES)
                .saturating_add(constant_bytes)
                .saturating_add(function_bytes)
                .saturating_add(module.code.verification_bytes())
        })
    }

    pub(super) fn install_script_reserving(
        &mut self,
        program: Arc<Program<Verified>>,
        reserved_slots: usize,
        reserved_bytes: usize,
    ) -> Result<ModuleId, RuntimeErrorKind> {
        Self::validate_dynamic_script(&program)
            .map_err(|reason| RuntimeErrorKind::InvalidDynamicScript { reason })?;
        if self.dynamic.len() >= self.limits.max_dynamic_modules {
            return Err(RuntimeErrorKind::DynamicModuleLimitExceeded {
                limit: self.limits.max_dynamic_modules,
            });
        }
        let bytes = Self::script_heap_cost(&program);
        let retained_bytes =
            bytes
                .checked_add(reserved_bytes)
                .ok_or(RuntimeErrorKind::HeapByteLimitExceeded {
                    limit: self.limits.max_heap_bytes,
                })?;
        self.ensure_allocation_capacity(reserved_slots, retained_bytes)?;
        self.charge_machine(bytes)?;
        let index = self.dynamic_base.checked_add(self.dynamic.len()).ok_or(
            RuntimeErrorKind::DynamicModuleLimitExceeded {
                limit: self.limits.max_dynamic_modules,
            },
        )?;
        let module = ModuleId::new(u32::try_from(index).map_err(|_| {
            RuntimeErrorKind::DynamicModuleLimitExceeded {
                limit: self.limits.max_dynamic_modules,
            }
        })?);
        preintern_program_names(&mut self.atoms, &program);
        self.dynamic.push(DynamicModule { program, bytes });
        self.registry.modules.push(ModuleInstance {
            binding_cells: Vec::new(),
            constant_cells: Vec::new(),
            constant_is_import: Vec::new(),
            namespace: None,
            import_meta: None,
            state: ModuleState::Unevaluated,
        });
        debug_assert_eq!(
            self.dynamic
                .last()
                .expect("installed script remains retained")
                .bytes,
            bytes
        );
        debug_assert_eq!(
            self.registry.modules.len(),
            self.dynamic_base + self.dynamic.len()
        );
        Ok(module)
    }

    pub(super) fn allocate_cell(
        &mut self,
        value: Value,
        module: ModuleId,
    ) -> Result<CellId, RuntimeError> {
        if self.registry.cells.len() >= self.limits.max_module_cells {
            return Err(self.program_error(
                module,
                RuntimeErrorKind::ModuleCellLimitExceeded {
                    limit: self.limits.max_module_cells,
                },
            ));
        }
        let id = CellId(self.registry.cells.len());
        self.registry.cells.push(Cell { value });
        Ok(id)
    }

    pub(crate) fn instantiate_modules(&mut self) -> Result<(), RuntimeError> {
        debug_assert!(
            self.dynamic.is_empty(),
            "module instantiation precedes dynamic script installation"
        );
        let program = self
            .program
            .expect("module registry operations require a whole program");
        self.registry.modules = program
            .modules()
            .iter()
            .map(|module| ModuleInstance {
                binding_cells: vec![None; module.bindings.len()],
                constant_is_import: vec![false; module.code.constants().len()],
                constant_cells: vec![None; module.code.constants().len()],
                namespace: None,
                import_meta: None,
                state: ModuleState::Unevaluated,
            })
            .collect();
        self.registry.local_modules = program
            .modules()
            .iter()
            .enumerate()
            .map(|(module_index, module)| {
                let name = match module.code.constants().get(module.name.get() as usize) {
                    Some(Constant::String(name)) => name.clone(),
                    _ => unreachable!("verified program module names are strings"),
                };
                (name, ModuleId::new(module_index as u32))
            })
            .collect();

        for module_index in 0..program.modules().len() {
            let module_id = ModuleId::new(module_index as u32);
            let bindings = program.modules()[module_index].bindings.clone();
            for (binding_index, binding) in bindings.into_iter().enumerate() {
                let initial = match binding.kind {
                    BindingKind::Hoisted => Some(Value::UNDEFINED),
                    BindingKind::Lexical => Some(Value::UNINITIALIZED),
                    BindingKind::Imported { .. } | BindingKind::Namespace { .. } => None,
                };
                if let Some(value) = initial {
                    let cell = self.allocate_cell(value, module_id)?;
                    self.registry.modules[module_index].binding_cells[binding_index] = Some(cell);
                }
            }
        }

        for module_index in 0..program.modules().len() {
            let module_id = ModuleId::new(module_index as u32);
            let bindings = program.modules()[module_index].bindings.clone();
            for (binding_index, binding) in bindings.into_iter().enumerate() {
                let cell = match binding.kind {
                    BindingKind::Hoisted | BindingKind::Lexical => continue,
                    BindingKind::Imported { edge, name } => {
                        let dependency = program.modules()[module_index].edges[edge.get() as usize];
                        match dependency.target {
                            EdgeTarget::External => {
                                let name = self.constant_text(module_id, name).clone();
                                self.external_export_cell(module_id, edge, &name)?
                            }
                            EdgeTarget::Local(target) => match program
                                .resolve_export(target, self.constant_text(module_id, name))
                            {
                                Some(ResolvedExport::Local { module, binding }) => {
                                    self.registry.modules[module.get() as usize].binding_cells
                                        [binding.get() as usize]
                                        .expect("own cells are allocated before aliases link")
                                }
                                Some(ResolvedExport::External { module, edge, name }) => {
                                    let name = self.constant_text(module, name).clone();
                                    self.external_export_cell(module, edge, &name)?
                                }
                                None => {
                                    return Err(self.program_error(
                                        module_id,
                                        RuntimeErrorKind::InvalidVerifiedProgram {
                                            module: module_id,
                                            instruction: Instruction::Import {
                                                dst: bamts_bytecode::Register::new(0),
                                                specifier: name,
                                            },
                                        },
                                    ));
                                }
                            },
                        }
                    }
                    BindingKind::Namespace { edge } => {
                        let dependency = program.modules()[module_index].edges[edge.get() as usize];
                        let namespace = match dependency.target {
                            EdgeTarget::Local(target) => {
                                self.module_namespace(target, module_id)?
                            }
                            EdgeTarget::External => self.external_namespace(module_id, edge)?,
                        };
                        self.allocate_cell(namespace, module_id)?
                    }
                };
                self.registry.modules[module_index].binding_cells[binding_index] = Some(cell);
            }
        }

        for module_index in 0..program.modules().len() {
            let bindings = &program.modules()[module_index].bindings;
            let constants = program.modules()[module_index].code.constants();
            for (constant_index, constant) in constants.iter().enumerate() {
                let Constant::String(name) = constant else {
                    continue;
                };
                if let Some((binding_index, binding)) =
                    bindings.iter().enumerate().find(|(_, binding)| {
                        self.constant_text(ModuleId::new(module_index as u32), binding.name) == name
                    })
                {
                    self.registry.modules[module_index].constant_cells[constant_index] =
                        self.registry.modules[module_index].binding_cells[binding_index];
                    self.registry.modules[module_index].constant_is_import[constant_index] = matches!(
                        binding.kind,
                        BindingKind::Imported { .. } | BindingKind::Namespace { .. }
                    );
                }
            }
        }
        Ok(())
    }

    pub(super) fn load_import_meta(&mut self, module: ModuleId) -> Result<Value, RuntimeErrorKind> {
        let module_index = module.get() as usize;
        if let Some(value) = self.registry.modules[module_index].import_meta {
            return Ok(value);
        }
        let module_name = self
            .constant_text(module, self.program_module(module).name)
            .clone();
        let url = self.host.import_meta_url(&module_name);
        let url_key = PropertyKey::Named(self.intern_str("url"));
        let bytes = url
            .len_units()
            .saturating_mul(2)
            .saturating_add(url_key.charge_bytes(&self.atoms).saturating_add(1));
        self.ensure_allocation_capacity(2, bytes)?;
        let url_value = self.allocate(HeapEntry::String(url))?;
        let mut properties = PropertyMap::default();
        properties.insert(
            &mut self.shapes,
            url_key,
            Property::Data {
                value: url_value,
                writable: true,
                enumerable: true,
                configurable: true,
            },
        );
        let value = self.allocate(HeapEntry::Object {
            properties,
            prototype: Some(self.intrinsics.object_prototype),
            boxed_primitive: None,
            extensible: true,
        })?;
        self.registry.modules[module_index].import_meta = Some(value);
        Ok(value)
    }

    pub(super) fn module_namespace(
        &mut self,
        target: ModuleId,
        requester: ModuleId,
    ) -> Result<Value, RuntimeError> {
        if let Some(value) = self.registry.modules[target.get() as usize].namespace {
            return Ok(value);
        }
        let exported_names: Vec<EcmaString> = self
            .program_module(target)
            .exports
            .iter()
            .map(|export| self.constant_text(target, export.name).clone())
            .collect();
        for exported_name in exported_names {
            if let Some(ResolvedExport::External { module, edge, name }) =
                self.program().resolve_export(target, &exported_name)
            {
                let name = self.constant_text(module, name).clone();
                self.external_export_cell(module, edge, &name)?;
            }
        }
        let value = self
            .allocate(HeapEntry::ModuleNamespace { module: target })
            .map_err(|kind| self.program_error(requester, kind))?;
        self.registry.modules[target.get() as usize].namespace = Some(value);
        Ok(value)
    }

    pub(super) fn external_specifier(&self, module: ModuleId, edge: EdgeId) -> Option<EcmaString> {
        let dependency = self.program_module(module).edges[edge.get() as usize];
        let specifier = self.constant_text(module, dependency.specifier);
        self.registry
            .external
            .contains_key(specifier)
            .then(|| specifier.clone())
    }

    pub(super) fn external_namespace(
        &mut self,
        module: ModuleId,
        edge: EdgeId,
    ) -> Result<Value, RuntimeError> {
        let Some(specifier) = self.external_specifier(module, edge) else {
            return Err(self.program_error(
                module,
                RuntimeErrorKind::ExternalModuleUnavailable { module, edge },
            ));
        };
        let export_names: Vec<EcmaString> = self.registry.external[&specifier]
            .exports
            .keys()
            .cloned()
            .collect();
        for name in export_names {
            self.external_export_cell(module, edge, &name)?;
        }
        Ok(self.registry.external[&specifier].namespace)
    }

    pub(super) fn external_export_cell(
        &mut self,
        module: ModuleId,
        edge: EdgeId,
        name: &EcmaString,
    ) -> Result<CellId, RuntimeError> {
        let Some(specifier) = self.external_specifier(module, edge) else {
            return Err(self.program_error(
                module,
                RuntimeErrorKind::ExternalModuleUnavailable { module, edge },
            ));
        };
        let Some(export) = self.registry.external[&specifier]
            .exports
            .get(name)
            .copied()
        else {
            return Err(self.program_error(
                module,
                RuntimeErrorKind::ExternalModuleUnavailable { module, edge },
            ));
        };
        if let Some(cell) = export.cell {
            return Ok(cell);
        }
        let cell = self.allocate_cell(export.value, module)?;
        self.registry
            .external
            .get_mut(&specifier)
            .expect("external module remains registered")
            .exports
            .get_mut(name)
            .expect("external export remains registered")
            .cell = Some(cell);
        Ok(cell)
    }

    pub(crate) fn resolve_import(
        &self,
        module: ModuleId,
        specifier: ConstantId,
    ) -> Result<ImportTarget, RuntimeErrorKind> {
        let name = self.constant_text(module, specifier);
        self.program_module(module)
            .edges
            .iter()
            .enumerate()
            .find(|(_, edge)| {
                edge.kind.has_dynamic() && self.constant_text(module, edge.specifier) == name
            })
            .map(|(index, edge)| match edge.target {
                EdgeTarget::Local(target) => ImportTarget::Local(target),
                EdgeTarget::External => ImportTarget::External(EdgeId::new(index as u32)),
            })
            .ok_or(RuntimeErrorKind::DynamicImportEdgeMissing { module, specifier })
    }

    pub(crate) fn imported_namespace(
        &mut self,
        requester: ModuleId,
        target: ImportTarget,
    ) -> Result<Value, RuntimeErrorKind> {
        match target {
            ImportTarget::Local(target) => self.module_namespace(target, requester),
            ImportTarget::External(edge) => self.external_namespace(requester, edge),
        }
        .map_err(|error| error.kind)
    }

    pub(crate) fn module_entry_suspends(&self, module: ModuleId) -> bool {
        let code = self.module_code(module);
        code.functions()[code.entry().get() as usize]
            .code()
            .iter()
            .any(|instruction| matches!(instruction, Instruction::Await { .. }))
    }

    /// Returns whether any module reachable from `module` through static
    /// local edges has a top-level-await entry. The native backend uses this
    /// to delegate whole async static graphs to the interpreter while keeping
    /// fully synchronous graphs native.
    pub(crate) fn module_graph_suspends(&self, module: ModuleId) -> bool {
        let mut seen = Vec::new();
        let mut stack = vec![module];
        while let Some(next) = stack.pop() {
            let index = next.get() as usize;
            if index >= seen.len() {
                seen.resize(index + 1, false);
            }
            if seen[index] {
                continue;
            }
            seen[index] = true;
            if self.module_entry_suspends(next) {
                return true;
            }
            for edge in self.program_module(next).edges.iter() {
                if !edge.kind.has_static() {
                    continue;
                }
                if let EdgeTarget::Local(dependency) = edge.target {
                    stack.push(dependency);
                }
            }
        }
        false
    }

    /// Runs a module entry whose static dependencies have all settled. A
    /// fully synchronous entry completes inline; an async entry runs its
    /// first turn and either settles (its terminal turn owns module-state
    /// settlement through `settle_async_step`) or suspends into
    /// [`ModuleState::EvaluatingAsync`]. Never drains the event loop:
    /// driving belongs to the root `evaluate` machine.
    pub(super) fn start_ready_entry(
        &mut self,
        module: ModuleId,
        pair: Option<ModulePending>,
    ) -> ModuleStart {
        if !self.module_entry_suspends(module) {
            return ModuleStart::Settled(self.run_sync_module_entry(module));
        }
        let pair = match pair {
            Some(pair) => pair,
            None => match self.create_module_async_pair(module) {
                Ok(pair) => pair,
                Err(failure) => {
                    return ModuleStart::Settled(Err(self.module_eval_failure(module, failure)));
                }
            },
        };
        let function = self.module_code(module).entry();
        let stop_depth = self.frames.len();
        if let Err(error) = self.push_frame(ActivationRequest {
            target: RuntimeFunction { module, function },
            captures: &[],
            context: None,
            this_value: Value::UNDEFINED,
            new_target: Value::UNDEFINED,
            arguments: &[],
            return_to: None,
        }) {
            return ModuleStart::Settled(Err(error));
        }
        if let Err(failure) =
            self.drive_and_settle_async(pair.record, pair.promise, stop_depth, None)
        {
            let error = self.module_eval_failure(module, failure);
            if !matches!(error.kind, RuntimeErrorKind::UncaughtThrow { .. }) {
                // A fatal failure before settlement leaves the module
                // retryable; throws are cached by the caller's settle.
                self.abort_module_evaluation(module);
            }
            return ModuleStart::Settled(Err(error));
        }
        match self.finish_module_start(module, pair) {
            Ok(start) => start,
            Err(error) => ModuleStart::Settled(Err(error)),
        }
    }

    /// Native-backend adapter: starts one module entry and, when it suspends,
    /// drives the bounded outer loop until the entry settles. Callers settle
    /// module state through `finish_module_evaluation`; only root evaluation
    /// contexts may reach this (no checkpoint may be active).
    pub(crate) fn run_module_entry(&mut self, module: ModuleId) -> Result<Execution, RuntimeError> {
        match self.start_ready_entry(module, None) {
            ModuleStart::Settled(result) => result,
            ModuleStart::Pending(pair) => self.drive_entry_to_settlement(pair, module),
            ModuleStart::Cached => unreachable!("a started entry is never cached"),
        }
    }

    /// Reads the terminal effect of one async entry's first turn: a recorded
    /// completion means the entry settled synchronously; otherwise it
    /// suspended and the module becomes async-pending on the shared pair.
    pub(super) fn finish_module_start(
        &mut self,
        module: ModuleId,
        pair: ModulePending,
    ) -> Result<ModuleStart, RuntimeError> {
        if self
            .async_module_completion_stored(pair.record)
            .map_err(|kind| self.program_error(module, kind))?
        {
            let completion = self
                .take_async_module_completion(pair.record, module)
                .map_err(|kind| self.program_error(module, kind))?;
            return Ok(ModuleStart::Settled(completion));
        }
        self.registry.modules[module.get() as usize].state = ModuleState::EvaluatingAsync {
            record: pair.record,
            promise: pair.promise,
            pending_deps: 0,
        };
        Ok(ModuleStart::Pending(pair))
    }

    /// Allocates the one shared evaluation record/promise pair for a module.
    /// When the DFS tail already classified pending static dependencies, the
    /// pair lives in `state` and this only clones it.
    pub(super) fn create_module_async_pair(
        &mut self,
        module: ModuleId,
    ) -> Result<ModulePending, EvalFailure> {
        if let ModuleState::EvaluatingAsync {
            record, promise, ..
        } = &self.registry.modules[module.get() as usize].state
        {
            return Ok(ModulePending {
                record: *record,
                promise: *promise,
            });
        }
        let promise = self.create_promise()?;
        let record = self.create_async_activation(promise, Some(module))?;
        Ok(ModulePending { record, promise })
    }

    /// Returns whether the entry's first turn already recorded a completion.
    pub(super) fn async_module_completion_stored(
        &self,
        record: Value,
    ) -> Result<bool, RuntimeErrorKind> {
        let index = self
            .runtime_slot(record)?
            .ok_or(RuntimeErrorKind::InvalidValue { value: record })?;
        let HeapEntry::AsyncActivation { completion, .. } = &self.heap[index] else {
            return Err(RuntimeErrorKind::InvalidValue { value: record });
        };
        Ok(completion.is_some())
    }

    pub(super) fn run_sync_module_entry(
        &mut self,
        module: ModuleId,
    ) -> Result<Execution, RuntimeError> {
        let function = self.module_code(module).entry();
        let stop_depth = self.frames.len();
        self.push_frame(ActivationRequest {
            target: RuntimeFunction { module, function },
            captures: &[],
            context: None,
            this_value: Value::UNDEFINED,
            new_target: Value::UNDEFINED,
            arguments: &[],
            return_to: None,
        })?;
        let result = self.run_loop(stop_depth).and_then(|execution| {
            execution.ok_or_else(|| {
                self.program_error(
                    module,
                    RuntimeErrorKind::InvalidVerifiedProgram {
                        module,
                        instruction: Instruction::Halt,
                    },
                )
            })
        });
        if result.is_err() {
            self.unwind_frames_to(stop_depth);
        }
        result
    }

    pub(super) fn module_eval_failure(
        &mut self,
        module: ModuleId,
        failure: EvalFailure,
    ) -> RuntimeError {
        match self.promise_rejection_value(failure) {
            Ok((value, origin)) => self.program_error(
                module,
                RuntimeErrorKind::UncaughtThrow {
                    value,
                    origin,
                    constructor_name: None,
                    message: None,
                },
            ),
            Err(EvalFailure::Runtime(kind)) => self.program_error(module, kind),
            Err(_) => unreachable!("failure materialization only fails at a runtime boundary"),
        }
    }

    pub(super) fn evaluate_import(&mut self, module: ModuleId) -> Result<(), RuntimeError> {
        // A pending dependency hands the raw (possibly partial) namespace to
        // the executing entry; the shared evaluation Promise already carries
        // completion to any pure dynamic importer.
        self.evaluate_module(module).map(|_| ())
    }

    pub(super) fn import_namespace(
        &mut self,
        requester: ModuleId,
        specifier: ConstantId,
    ) -> Result<Value, EvalFailure> {
        let target = self
            .resolve_import(requester, specifier)
            .map_err(EvalFailure::Runtime)?;
        let ImportTarget::Local(module) = target else {
            return self
                .imported_namespace(requester, target)
                .map_err(EvalFailure::Runtime);
        };
        if self.import_edge_has_static(requester, specifier) {
            // A static (or coalesced static+dynamic) edge always yields the
            // raw namespace: settled dependencies finished before this entry
            // ran, pending ones hand over the partial cycle namespace, and
            // stored failures rethrow at this site.
            self.evaluate_import(module)
                .map_err(|error| import_failure(&error))?;
            return self
                .imported_namespace(requester, target)
                .map_err(EvalFailure::Runtime);
        }
        match self.import_dynamic(requester, module)? {
            DynamicImport::Ready(value) | DynamicImport::Pending(value) => Ok(value),
            DynamicImport::Failed(error) => Err(import_failure(&error)),
        }
    }

    /// Pure dynamic import of a local module. Only an in-flight
    /// [`ModuleState::EvaluatingAsync`] target hands out its shared
    /// evaluation Promise, so every concurrent `import()` observes the
    /// identical Promise object; every other state yields the raw namespace
    /// or the stored failure.
    pub(super) fn import_dynamic(
        &mut self,
        requester: ModuleId,
        target: ModuleId,
    ) -> Result<DynamicImport, EvalFailure> {
        match self.registry.modules[target.get() as usize].state.clone() {
            ModuleState::EvaluatingAsync { promise, .. } => Ok(DynamicImport::Pending(promise)),
            ModuleState::Evaluating | ModuleState::Evaluated(Ok(())) => self
                .imported_namespace(requester, ImportTarget::Local(target))
                .map(DynamicImport::Ready)
                .map_err(EvalFailure::Runtime),
            ModuleState::Evaluated(Err(error)) => Ok(DynamicImport::Failed(error)),
            ModuleState::Unevaluated => match self.evaluate_module(target) {
                Ok(ModuleStart::Settled(_)) | Ok(ModuleStart::Cached) => self
                    .imported_namespace(requester, ImportTarget::Local(target))
                    .map(DynamicImport::Ready)
                    .map_err(EvalFailure::Runtime),
                Ok(ModuleStart::Pending(pair)) => Ok(DynamicImport::Pending(pair.promise)),
                Err(error) => Ok(DynamicImport::Failed(error)),
            },
        }
    }

    /// Resolves a runtime `import()` specifier without requiring an edge.
    /// Declared requester edges take precedence, then exact external lookup.
    /// Relative `./` and `../` specifiers then resolve against the requester's
    /// canonical module directory through the bundled-local name map. Absolute
    /// and other opaque strings are never treated as local paths.
    pub(super) fn resolve_dynamic_specifier(
        &self,
        requester: ModuleId,
        specifier: &EcmaString,
    ) -> Option<DynamicImportTarget> {
        if let Some(edge) = self
            .program_module(requester)
            .edges
            .iter()
            .find(|edge| self.constant_text(requester, edge.specifier) == specifier)
        {
            match edge.target {
                EdgeTarget::Local(target) => return Some(DynamicImportTarget::Local(target)),
                EdgeTarget::External if self.registry.external.contains_key(specifier) => {
                    return Some(DynamicImportTarget::External(specifier.clone()));
                }
                EdgeTarget::External => return None,
            }
        }
        if self.registry.external.contains_key(specifier) {
            return Some(DynamicImportTarget::External(specifier.clone()));
        }
        if !is_relative_module_specifier(specifier) {
            return None;
        }
        let requester_name = self.constant_text(requester, self.program_module(requester).name);
        let resolved = resolve_relative_against_module_name(requester_name, specifier);
        self.registry
            .local_modules
            .get(&resolved)
            .copied()
            .map(DynamicImportTarget::Local)
    }
}
