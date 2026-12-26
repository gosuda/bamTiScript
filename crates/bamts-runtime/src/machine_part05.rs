use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn run_loop(
        &mut self,
        stop_depth: usize,
    ) -> Result<Option<Execution>, RuntimeError> {
        if self.frames.len().saturating_add(self.native_depth) > self.limits.max_call_depth
            || self.native_stack_exhausted()
        {
            return Err(self.error_here(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            }));
        }
        if self.live_registers > self.limits.max_total_registers {
            return Err(self.error_here(RuntimeErrorKind::RegisterLimitExceeded {
                limit: self.limits.max_total_registers,
            }));
        }

        loop {
            let frame_index = self.frames.len() - 1;
            let (module_id, function_index, pc) = {
                let frame = &self.frames[frame_index];
                (frame.module, frame.function, frame.pc)
            };
            if let Err(kind) = self.consume_fuel(1) {
                return Err(self.error_at(kind, function_index, pc));
            }
            self.collect_if_pending();
            let instruction = self.module_code(module_id).functions()[function_index].code()[pc];

            match instruction {
                Instruction::LoadConst { dst, constant } => {
                    let value = self.load_constant(constant, function_index, pc)?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::Move { dst, src } => {
                    let value = self.read_register(frame_index, src.get());
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::Unary { dst, op, operand } => {
                    let value = self.read_register(frame_index, operand.get());
                    match self.eval_unary(op, value) {
                        Ok(result) => {
                            self.write_register(frame_index, dst.get(), result);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::Binary {
                    dst,
                    op,
                    left,
                    right,
                } => {
                    let left = self.read_register(frame_index, left.get());
                    let right = self.read_register(frame_index, right.get());
                    match self.eval_binary(op, left, right) {
                        Ok(result) => {
                            self.write_register(frame_index, dst.get(), result);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::CreateObject { dst } => {
                    let value = self
                        .allocate(HeapEntry::Object {
                            properties: PropertyMap::default(),
                            prototype: Some(self.intrinsics.object_prototype),
                            boxed_primitive: None,
                            extensible: true,
                        })
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::ToObject { dst, src } => {
                    let source = self.read_register(frame_index, src.get());
                    match self.value_to_object(source) {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::CreateArray { dst } => {
                    let value = self
                        .allocate(HeapEntry::Array {
                            kind: ArrayElementKind::for_elements(&[]),
                            elements: Vec::new(),
                            properties: PropertyMap::default(),
                            prototype: Some(self.intrinsics.array_prototype),
                            extensible: true,
                            length_writable: true,
                        })
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::CreateCell { dst } => {
                    let elements = vec![Value::UNINITIALIZED];
                    let value = self
                        .allocate(HeapEntry::Array {
                            kind: ArrayElementKind::for_elements(&elements),
                            elements,
                            properties: PropertyMap::default(),
                            prototype: Some(self.intrinsics.array_prototype),
                            extensible: true,
                            length_writable: true,
                        })
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::CreateClosure {
                    dst,
                    function,
                    captures,
                } => match self.read_captures(frame_index, captures.get(), function) {
                    Ok(captures) => {
                        let properties = self
                            .closure_properties(module_id, function)
                            .map_err(|kind| self.error_at(kind, function_index, pc))?;
                        let value = self
                            .allocate(HeapEntry::Function {
                                module: module_id,
                                function,
                                captures,
                                context: self.frames[frame_index].context,
                                properties,
                                prototype: Some(self.closure_prototype(module_id, function)),
                                extensible: true,
                            })
                            .map_err(|kind| self.error_at(kind, function_index, pc))?;
                        self.write_register(frame_index, dst.get(), value);
                        self.frames[frame_index].pc = pc + 1;
                    }
                    Err(failure) => self.resolve_failure(failure, pc)?,
                },
                Instruction::GetProperty { dst, object, key } => {
                    let object = self.read_register(frame_index, object.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.computed_property_key(object, key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    let hit = self.property_site_hit_get(
                        module_id,
                        FunctionId::new(function_index as u32),
                        pc,
                        object,
                        &key,
                    );
                    let result = match hit {
                        Some(value) => Ok(value),
                        None => {
                            let value = self.internal_get(object, &key, object);
                            if value.is_ok() {
                                self.property_site_record_get(
                                    module_id,
                                    FunctionId::new(function_index as u32),
                                    pc,
                                    object,
                                    &key,
                                );
                            }
                            value
                        }
                    };
                    match result {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::SetProperty { object, key, value } => {
                    let object = self.read_register(frame_index, object.get());
                    let value = self.read_register(frame_index, value.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.computed_property_key(object, key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    let hit = self.property_site_hit_set(
                        module_id,
                        FunctionId::new(function_index as u32),
                        pc,
                        object,
                        &key,
                        value,
                    );
                    let result = if hit.is_some() {
                        Ok(true)
                    } else {
                        let stored = self.internal_set(object, key.clone(), value, object);
                        if matches!(stored, Ok(true)) {
                            self.property_site_record_set(
                                module_id,
                                FunctionId::new(function_index as u32),
                                pc,
                                object,
                                &key,
                            );
                        }
                        stored
                    };
                    match result {
                        Ok(true) => self.frames[frame_index].pc = pc + 1,
                        Ok(false) if self.is_sloppy(module_id, function_index) => {
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Ok(false) => {
                            self.resolve_failure(
                                EvalFailure::Throw(ThrowOrigin::TypeError {
                                    operation: "assign to read only property",
                                }),
                                pc,
                            )?;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::DeleteProperty { dst, object, key } => {
                    let object = self.read_register(frame_index, object.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.computed_property_key(object, key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    let deleted = self.internal_delete(object, &key).and_then(|deleted| {
                        self.deletion_result(module_id, function_index, deleted)
                    });
                    match deleted {
                        Ok(deleted) => {
                            self.write_register(frame_index, dst.get(), Value::boolean(deleted));
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::DefineAccessor {
                    object,
                    key,
                    accessor,
                    kind,
                } => {
                    let object = self.read_register(frame_index, object.get());
                    let accessor = self.read_register(frame_index, accessor.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.observable_property_key(key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    match self.define_accessor(object, key, accessor, kind) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::DefineDataProperty { object, key, value } => {
                    let object = self.read_register(frame_index, object.get());
                    let value = self.read_register(frame_index, value.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.observable_property_key(key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    match self.define_descriptor(
                        object,
                        key,
                        Property::Data {
                            value,
                            writable: true,
                            enumerable: false,
                            configurable: true,
                        },
                    ) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::LoadOwnDescriptorSlot {
                    dst,
                    object,
                    key,
                    slot,
                } => {
                    let object = self.read_register(frame_index, object.get());
                    let key = self.read_register(frame_index, key.get());
                    match self.load_own_descriptor_slot(object, key, slot) {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::DefineOwnDescriptorSlot {
                    object,
                    key,
                    src,
                    slot,
                } => {
                    let object = self.read_register(frame_index, object.get());
                    let key = self.read_register(frame_index, key.get());
                    let src = self.read_register(frame_index, src.get());
                    match self.define_own_descriptor_slot(object, key, src, slot) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::Call {
                    dst,
                    callee,
                    this_value,
                    arguments,
                } => {
                    let callee = self.read_register(frame_index, callee.get());
                    let this_value = self.read_register(frame_index, this_value.get());
                    match self.read_arguments(frame_index, arguments.get()) {
                        Ok(arguments) => {
                            self.frames[frame_index].pc = pc + 1;
                            self.execute_call(CallRequest {
                                callee,
                                this_value,
                                arguments: &arguments,
                                destination: Some(dst.get()),
                                call_pc: pc,
                                constructed: None,
                                new_target: Value::UNDEFINED,
                            })?;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::Construct {
                    dst,
                    callee,
                    arguments,
                } => {
                    let callee = self.read_register(frame_index, callee.get());
                    match self.read_arguments(frame_index, arguments.get()) {
                        Ok(arguments) => {
                            self.frames[frame_index].pc = pc + 1;
                            self.execute_construct(callee, callee, &arguments, dst.get(), pc)?;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ConstructWithNewTarget {
                    dst,
                    callee,
                    new_target,
                    arguments,
                } => {
                    let callee = self.read_register(frame_index, callee.get());
                    let new_target = self.read_register(frame_index, new_target.get());
                    match self.read_arguments(frame_index, arguments.get()) {
                        Ok(arguments) => {
                            self.frames[frame_index].pc = pc + 1;
                            self.execute_construct(callee, new_target, &arguments, dst.get(), pc)?;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::LoadGlobal { dst, name } => match self.load_global(module_id, name) {
                    Ok(Some(value)) => {
                        self.write_register(frame_index, dst.get(), value);
                        self.frames[frame_index].pc = pc + 1;
                    }
                    Ok(None) => self.throw(
                        Value::UNDEFINED,
                        ThrowOrigin::ReferenceError {
                            operation: "global is not defined",
                        },
                        pc,
                    )?,
                    Err(failure) => self.resolve_failure(failure, pc)?,
                },
                Instruction::StoreGlobal { name, value } => {
                    let value = self.read_register(frame_index, value.get());
                    let sloppy = self.is_sloppy(module_id, function_index);
                    match self.store_global(module_id, name, value, sloppy) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::TypeOfGlobal { dst, name } => {
                    match self.load_global(module_id, name) {
                        Ok(value) => {
                            let text = value.map_or("undefined", |value| self.type_of(value));
                            let value = self
                                .allocate(HeapEntry::String(EcmaString::encode(text)))
                                .map_err(|kind| self.error_at(kind, function_index, pc))?;
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::LoadThis { dst } => {
                    let this_value = self.frames[frame_index].this_value;
                    match self.bind_this(module_id, function_index, this_value) {
                        Ok(value) => {
                            self.frames[frame_index].this_value = value;
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::LoadArguments { dst } => {
                    let value = self.materialize_arguments(frame_index, function_index, pc)?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::LoadNewTarget { dst } => {
                    let value = self.frames[frame_index].new_target;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::LoadImportMeta { dst } => {
                    let value = self
                        .load_import_meta(module_id)
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::ArrayPush { array, value } => {
                    let array = self.read_register(frame_index, array.get());
                    let value = self.read_register(frame_index, value.get());
                    match self.array_push(array, value) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ArrayExtend { array, iterable } => {
                    let array = self.read_register(frame_index, array.get());
                    let iterable = self.read_register(frame_index, iterable.get());
                    match self.array_extend(array, iterable) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ObjectSpread { target, source } => {
                    let target = self.read_register(frame_index, target.get());
                    let source = self.read_register(frame_index, source.get());
                    match self.object_spread(target, source) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::SetPrototype { object, prototype } => {
                    let object = self.read_register(frame_index, object.get());
                    let prototype = self.read_register(frame_index, prototype.get());
                    match self.set_prototype(object, prototype) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::CreatePrivateName { dst, description } => {
                    let description = self.constant_string(description).clone();
                    let value = self
                        .allocate(HeapEntry::PrivateName { description })
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::CreateRegExp {
                    dst,
                    pattern,
                    flags,
                } => {
                    let pattern = self.constant_string(pattern).clone();
                    let flags = self.constant_string(flags).clone();
                    let properties = intrinsics::builtins::initial_regexp_properties(
                        &mut self.atoms,
                        &mut self.shapes,
                    );
                    let value = self
                        .allocate(HeapEntry::RegExp {
                            pattern,
                            flags,
                            properties,
                            prototype: Some(self.intrinsics.regexp_prototype()),
                            extensible: true,
                        })
                        .map_err(|kind| self.error_at(kind, function_index, pc))?;
                    self.write_register(frame_index, dst.get(), value);
                    self.frames[frame_index].pc = pc + 1;
                }
                Instruction::GetIterator { dst, src, kind } => {
                    let src = self.read_register(frame_index, src.get());
                    match self.create_iterator(src, kind) {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::IteratorNext {
                    done,
                    value,
                    iterator,
                } => {
                    let iterator = self.read_register(frame_index, iterator.get());
                    match self.iterator_next(iterator) {
                        Ok((is_done, produced)) => {
                            self.write_register(frame_index, done.get(), Value::boolean(is_done));
                            self.write_register(frame_index, value.get(), produced);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::IteratorStep { dst, iterator } => {
                    let iterator = self.read_register(frame_index, iterator.get());
                    match self.iterator_step(iterator) {
                        Ok(result) => {
                            self.write_register(frame_index, dst.get(), result);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::IteratorResult {
                    done,
                    value,
                    result,
                } => {
                    let result = self.read_register(frame_index, result.get());
                    match self.iterator_result_parts(result) {
                        Ok((is_done, produced)) => {
                            self.write_register(frame_index, done.get(), Value::boolean(is_done));
                            self.write_register(frame_index, value.get(), produced);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::IteratorClose {
                    result,
                    called,
                    iterator,
                    mode,
                } => {
                    let iterator = self.read_register(frame_index, iterator.get());
                    let (close, was_called) = self.close_iterator_raw(iterator);
                    match (close, mode) {
                        (Ok(value), _) => {
                            self.write_register(
                                frame_index,
                                called.get(),
                                Value::boolean(was_called),
                            );
                            self.write_register(frame_index, result.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        (Err(EvalFailure::Runtime(kind)), _) => {
                            return Err(self.error_here_at(kind, pc));
                        }
                        (Err(failure), IteratorCloseMode::Propagate) => {
                            self.resolve_failure(failure, pc)?;
                        }
                        (Err(_), IteratorCloseMode::PreserveAbrupt) => {
                            self.write_register(
                                frame_index,
                                called.get(),
                                Value::boolean(was_called),
                            );
                            self.write_register(frame_index, result.get(), Value::UNDEFINED);
                            self.frames[frame_index].pc = pc + 1;
                        }
                    }
                }
                Instruction::RequireCloseResult { result, called } => {
                    let result = self.read_register(frame_index, result.get());
                    let called = self.read_register(frame_index, called.get());
                    if called == Value::TRUE && !self.is_object(result) {
                        self.resolve_failure(
                            EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "iterator.return() returned a non-object",
                            }),
                            pc,
                        )?;
                    } else {
                        self.frames[frame_index].pc = pc + 1;
                    }
                }
                Instruction::DisposeCapture {
                    method,
                    kind,
                    src,
                    hint,
                } => {
                    let src = self.read_register(frame_index, src.get());
                    match self.dispose_capture_raw(src, hint) {
                        Ok((captured_method, captured_kind)) => {
                            self.write_register(frame_index, method.get(), captured_method);
                            self.write_register(
                                frame_index,
                                kind.get(),
                                Value::int32(captured_kind),
                            );
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::SuppressError {
                    dst,
                    error,
                    suppressed,
                } => {
                    let error = self.read_register(frame_index, error.get());
                    let suppressed = self.read_register(frame_index, suppressed.get());
                    match self.make_suppressed_error(error, suppressed) {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::WithHasBinding { dst, object, key } => {
                    let object = self.read_register(frame_index, object.get());
                    let key = self.read_register(frame_index, key.get());
                    match self.with_has_binding(object, key) {
                        Ok(found) => {
                            self.write_register(frame_index, dst.get(), Value::boolean(found));
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::Jump { target } => {
                    self.frames[frame_index].pc = target.get() as usize;
                }
                Instruction::JumpIfTrue { condition, target } => {
                    let condition = self.read_register(frame_index, condition.get());
                    self.frames[frame_index].pc = if self.truthy(condition) {
                        target.get() as usize
                    } else {
                        pc + 1
                    };
                }
                Instruction::JumpIfFalse { condition, target } => {
                    let condition = self.read_register(frame_index, condition.get());
                    self.frames[frame_index].pc = if self.truthy(condition) {
                        pc + 1
                    } else {
                        target.get() as usize
                    };
                }
                Instruction::Return { value } => {
                    let value = self.read_register(frame_index, value.get());
                    if let Some(execution) = self.complete_frame(value) {
                        return Ok(Some(execution));
                    }
                    if self.frames.len() == stop_depth {
                        return Ok(None);
                    }
                }
                Instruction::Throw { value } => {
                    let value = self.read_register(frame_index, value.get());
                    self.throw(value, ThrowOrigin::Bytecode, pc)?;
                }
                Instruction::Await { src, .. }
                    if self
                        .async_boundaries
                        .last()
                        .is_some_and(|boundary| *boundary == frame_index) =>
                {
                    let awaited = self.read_register(frame_index, src.get());
                    let frame = self.frames.pop().expect("async activation is executing");
                    self.context_global = frame.outer_context;
                    self.pending_async_suspend = Some((
                        awaited,
                        SuspendedActivation {
                            target: RuntimeFunction {
                                module: frame.module,
                                function: FunctionId::new(frame.function as u32),
                            },
                            registers: frame.registers,
                            this_value: frame.this_value,
                            new_target: frame.new_target,
                            args: frame.args,
                            context: frame.context,
                            arguments_object: frame.arguments_object,
                            resume_token: pc as u32 + 1,
                        },
                    ));
                    return Ok(None);
                }
                Instruction::Suspend { src, .. }
                    if self
                        .generator_boundaries
                        .last()
                        .is_some_and(|boundary| *boundary == frame_index) =>
                {
                    let value = self.read_register(frame_index, src.get());
                    let frame = self
                        .frames
                        .pop()
                        .expect("generator activation is executing");
                    self.context_global = frame.outer_context;
                    self.pending_generator_resume = Some(GeneratorResume::Yield {
                        value,
                        activation: SuspendedActivation {
                            target: RuntimeFunction {
                                module: frame.module,
                                function: FunctionId::new(frame.function as u32),
                            },
                            registers: frame.registers,
                            this_value: frame.this_value,
                            new_target: frame.new_target,
                            args: frame.args,
                            arguments_object: frame.arguments_object,
                            context: frame.context,
                            resume_token: pc as u32 + 1,
                        },
                    });
                    return Ok(None);
                }
                Instruction::Suspend { .. } => {
                    self.throw_type("suspend outside an engine-owned event loop", pc)?;
                }
                Instruction::Await { .. } => {
                    self.throw_type("await outside an engine-owned event loop", pc)?;
                }
                Instruction::Import { dst, specifier } => {
                    match self.import_namespace(module_id, specifier) {
                        Ok(namespace) => {
                            self.write_register(frame_index, dst.get(), namespace);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ImportDynamic { dst, specifier } => {
                    let specifier = self.read_register(frame_index, specifier.get());
                    match self.import_dynamic_expression(module_id, specifier) {
                        Ok(promise) => {
                            self.write_register(frame_index, dst.get(), promise);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::GetSuper {
                    dst,
                    home,
                    receiver,
                    key,
                } => {
                    let home = self.read_register(frame_index, home.get());
                    let receiver = self.read_register(frame_index, receiver.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.observable_property_key(key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    match self.get_super(home, receiver, &key) {
                        Ok(value) => {
                            self.write_register(frame_index, dst.get(), value);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::SetSuper {
                    home,
                    receiver,
                    key,
                    value,
                } => {
                    let home = self.read_register(frame_index, home.get());
                    let receiver = self.read_register(frame_index, receiver.get());
                    let key_value = self.read_register(frame_index, key.get());
                    let key = match self.observable_property_key(key_value) {
                        Ok(key) => key,
                        Err(failure) => {
                            self.resolve_failure(failure, pc)?;
                            continue;
                        }
                    };
                    let value = self.read_register(frame_index, value.get());
                    match self.set_super(home, receiver, key, value) {
                        Ok(SetOutcome::Done) => self.frames[frame_index].pc = pc + 1,
                        Ok(SetOutcome::Setter(setter)) => {
                            self.frames[frame_index].pc = pc + 1;
                            self.execute_call(CallRequest {
                                callee: setter,
                                this_value: receiver,
                                arguments: &[value],
                                destination: None,
                                call_pc: pc,
                                constructed: None,
                                new_target: Value::UNDEFINED,
                            })?;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ImportAttributes {
                    dst,
                    specifier,
                    attributes,
                } => {
                    let attributes = self.read_register(frame_index, attributes.get());
                    match self.import_namespace_with_attributes(module_id, specifier, attributes) {
                        Ok(namespace) => {
                            self.write_register(frame_index, dst.get(), namespace);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ImportDynamicAttributes {
                    dst,
                    specifier,
                    attributes,
                } => {
                    let specifier = self.read_register(frame_index, specifier.get());
                    let attributes = self.read_register(frame_index, attributes.get());
                    match self
                        .import_dynamic_expression_with_attributes(module_id, specifier, attributes)
                    {
                        Ok(promise) => {
                            self.write_register(frame_index, dst.get(), promise);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::CopyDataProperties {
                    target,
                    source,
                    excluded,
                } => {
                    let target = self.read_register(frame_index, target.get());
                    let source = self.read_register(frame_index, source.get());
                    let excluded = self.read_register(frame_index, excluded.get());
                    match self.copy_data_properties(target, source, excluded) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::GetTemplateObject { dst, cooked, raw } => {
                    let cooked = self.read_register(frame_index, cooked.get());
                    let raw = self.read_register(frame_index, raw.get());
                    match self.template_object(cooked, raw) {
                        Ok(template) => {
                            self.write_register(frame_index, dst.get(), template);
                            self.frames[frame_index].pc = pc + 1;
                        }
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::RequireGlobalBinding { name } => {
                    match self.require_global_binding(module_id, name) {
                        Ok(()) => self.frames[frame_index].pc = pc + 1,
                        Err(failure) => self.resolve_failure(failure, pc)?,
                    }
                }
                Instruction::ThrowIntrinsicError { kind, message } => {
                    let failure = self.throw_intrinsic_error(module_id, kind, message);
                    self.resolve_failure(failure, pc)?;
                }
                Instruction::Export { .. } => {
                    return Err(self.error_here_at(
                        RuntimeErrorKind::InvalidVerifiedProgram {
                            module: module_id,
                            instruction,
                        },
                        pc,
                    ));
                }
                Instruction::Halt => {
                    if let Some(execution) = self.complete_frame(Value::UNDEFINED) {
                        return Ok(Some(execution));
                    }
                    if self.frames.len() == stop_depth {
                        return Ok(None);
                    }
                }
            }
        }
    }
}
