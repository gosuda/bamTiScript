use super::*;

impl<'m, 'h, H: Host> NativeEngine<'m, 'h, H> {
    /// Every helper except a call and a construction.
    #[inline(never)]
    pub(super) fn helper(&self, frame: &mut NativeFrame<'_>, call: HelperCall) -> HelperResult {
        let module = ModuleId::new(frame.module_id());
        'result: {
            match call {
                HelperCall::LoadConstant { const_id } => {
                    let result = self
                        .machine
                        .borrow_mut()
                        .load_constant_value(module, ConstantId::new(const_id));
                    match result {
                        Ok(value) => HelperResult::normal(value),
                        Err(kind) => self.fatal(kind),
                    }
                }
                HelperCall::Unary { op, operand } => match unary_from_selector(op) {
                    Some(op) => {
                        self.observe_operands(frame.pc(), &[operand]);
                        let result = self.machine.borrow_mut().eval_unary(op, operand);
                        self.eval_result(result)
                    }
                    None => self.fatal(RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    }),
                },
                HelperCall::Binary { op, left, right } => match binary_from_selector(op) {
                    Some(op) => {
                        self.observe_operands(frame.pc(), &[left, right]);
                        let result = self.machine.borrow_mut().eval_binary(op, left, right);
                        self.eval_result(result)
                    }
                    None => self.fatal(RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    }),
                },
                HelperCall::CreateObject => {
                    let prototype = self.machine.borrow().intrinsics.object_prototype;
                    self.allocated(HeapEntry::Object {
                        properties: PropertyMap::default(),
                        prototype: Some(prototype),
                        boxed_primitive: None,
                        extensible: true,
                    })
                }
                HelperCall::ToObject { value } => {
                    let result = self.machine.borrow_mut().value_to_object(value);
                    self.eval_result(result)
                }
                HelperCall::CreateArray => {
                    let prototype = self.machine.borrow().intrinsics.array_prototype;
                    self.allocated(HeapEntry::Array {
                        kind: ArrayElementKind::for_elements(&[]),
                        elements: Vec::new(),
                        properties: PropertyMap::default(),
                        prototype: Some(prototype),
                        extensible: true,
                        length_writable: true,
                    })
                }
                HelperCall::CreateCell => {
                    let prototype = self.machine.borrow().intrinsics.array_prototype;
                    let elements = vec![Value::UNINITIALIZED];
                    self.allocated(HeapEntry::Array {
                        kind: ArrayElementKind::for_elements(&elements),
                        elements,
                        properties: PropertyMap::default(),
                        prototype: Some(prototype),
                        extensible: true,
                        length_writable: true,
                    })
                }
                HelperCall::CreateClosure {
                    function_id,
                    captures,
                } => {
                    let function = FunctionId::new(function_id);
                    let materialized = self
                        .machine
                        .borrow()
                        .captures_from_array(module, captures, function);
                    let context = self.machine.borrow().context_global;
                    match materialized {
                        Ok(captures) => {
                            let prototype =
                                self.machine.borrow().closure_prototype(module, function);
                            let properties = self
                                .machine
                                .borrow_mut()
                                .closure_properties(module, function);
                            let properties = match properties {
                                Ok(properties) => properties,
                                Err(kind) => break 'result self.fatal(kind),
                            };
                            self.allocated(HeapEntry::Function {
                                module,
                                function,
                                captures,
                                context,
                                properties,
                                prototype: Some(prototype),
                                extensible: true,
                            })
                        }
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::GetProperty { object, key, site } => {
                    let key_value = key;
                    let key = {
                        let coerced = self.machine.borrow_mut().computed_property_key(object, key);
                        match coerced {
                            Ok(key) => key,
                            Err(failure) => break 'result self.fail(failure),
                        }
                    };
                    let target = self.running_function();
                    let cached = self.machine.borrow_mut().property_site_hit_get(
                        target.module,
                        target.function,
                        site as usize,
                        object,
                        &key,
                    );
                    if let Some(value) = cached {
                        self.observe_operands(site, &[key_value, value]);
                        break 'result self.validated(value);
                    }
                    let outcome = self.machine.borrow_mut().internal_get(object, &key, object);
                    if outcome.is_ok() {
                        self.machine.borrow_mut().property_site_record_get(
                            target.module,
                            target.function,
                            site as usize,
                            object,
                            &key,
                        );
                    }
                    match outcome {
                        Ok(value) => {
                            self.observe_operands(site, &[key_value, value]);
                            self.validated(value)
                        }
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::SetProperty {
                    object,
                    key,
                    value,
                    site,
                } => {
                    let key_value = key;
                    let numeric_array_hit = self
                        .machine
                        .borrow()
                        .can_set_array_element_number(object, key_value, value);
                    let key = {
                        let coerced = self.machine.borrow_mut().computed_property_key(object, key);
                        match coerced {
                            Ok(key) => key,
                            Err(failure) => break 'result self.fail(failure),
                        }
                    };
                    let target = self.running_function();
                    let cached = self.machine.borrow_mut().property_site_hit_set(
                        target.module,
                        target.function,
                        site as usize,
                        object,
                        &key,
                        value,
                    );
                    if cached.is_some() {
                        self.observe_operands(site, &[Value::UNDEFINED]);
                        break 'result HelperResult::normal(Value::UNDEFINED);
                    }
                    let outcome =
                        self.machine
                            .borrow_mut()
                            .internal_set(object, key.clone(), value, object);
                    if matches!(outcome, Ok(true)) {
                        self.machine.borrow_mut().property_site_record_set(
                            target.module,
                            target.function,
                            site as usize,
                            object,
                            &key,
                        );
                    }
                    match outcome {
                        Ok(true) => {
                            if numeric_array_hit {
                                self.observe_operands(site, &[key_value, value]);
                            } else {
                                self.observe_operands(site, &[Value::UNDEFINED]);
                            }
                            HelperResult::normal(Value::UNDEFINED)
                        }
                        Ok(false) if self.running_is_sloppy() => {
                            self.observe_operands(site, &[Value::UNDEFINED]);
                            HelperResult::normal(Value::UNDEFINED)
                        }
                        Ok(false) => {
                            self.pending_throw.set(Some(PendingThrow {
                                value: Value::UNDEFINED,
                                origin: ThrowOrigin::TypeError {
                                    operation: "assign to read only property",
                                },
                            }));
                            HelperResult::throw(Value::UNDEFINED)
                        }
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::DeleteProperty { object, key } => {
                    let key = {
                        let coerced = self.machine.borrow_mut().computed_property_key(object, key);
                        match coerced {
                            Ok(key) => key,
                            Err(failure) => break 'result self.fail(failure),
                        }
                    };
                    let deleted = self.machine.borrow_mut().internal_delete(object, &key);
                    let target = self.running_function();
                    let deleted = deleted.and_then(|deleted| {
                        self.machine.borrow().deletion_result(
                            target.module,
                            target.function.get() as usize,
                            deleted,
                        )
                    });
                    match deleted {
                        Ok(deleted) => HelperResult::normal(Value::boolean(deleted)),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::DefineAccessor {
                    object,
                    key,
                    accessor,
                    kind,
                } => {
                    let kind = match accessor_from_selector(kind) {
                        Some(kind) => kind,
                        None => {
                            break 'result self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            });
                        }
                    };
                    let key = {
                        let coerced = self.machine.borrow_mut().observable_property_key(key);
                        match coerced {
                            Ok(key) => key,
                            Err(failure) => break 'result self.fail(failure),
                        }
                    };
                    let defined = self
                        .machine
                        .borrow_mut()
                        .define_accessor(object, key, accessor, kind);
                    match defined {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::DefineDataProperty { object, key, value } => {
                    let key = {
                        let coerced = self.machine.borrow_mut().observable_property_key(key);
                        match coerced {
                            Ok(key) => key,
                            Err(failure) => break 'result self.fail(failure),
                        }
                    };
                    let defined = self.machine.borrow_mut().define_descriptor(
                        object,
                        key,
                        Property::Data {
                            value,
                            writable: true,
                            enumerable: false,
                            configurable: true,
                        },
                    );
                    match defined {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::LoadOwnDescriptorSlot { object, key, slot } => {
                    let slot = match descriptor_slot_from_selector(slot) {
                        Some(slot) => slot,
                        None => {
                            break 'result self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            });
                        }
                    };
                    let read = self
                        .machine
                        .borrow_mut()
                        .load_own_descriptor_slot(object, key, slot);
                    match read {
                        Ok(value) => HelperResult::normal(value),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::DefineOwnDescriptorSlot {
                    object,
                    key,
                    src,
                    slot,
                } => {
                    let slot = match descriptor_slot_from_selector(slot) {
                        Some(slot) => slot,
                        None => {
                            break 'result self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            });
                        }
                    };
                    let defined = self
                        .machine
                        .borrow_mut()
                        .define_own_descriptor_slot(object, key, src, slot);
                    match defined {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::WithHasBinding { object, key } => {
                    // Shared Object Environment Record HasBinding. Machine owns the
                    // getter path via call_value; scope the RefCell borrow to this
                    // single call so no outer borrow spans getter re-entry.
                    let found = self.machine.borrow_mut().with_has_binding(object, key);
                    match found {
                        Ok(found) => HelperResult::normal(Value::boolean(found)),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::GetSuper {
                    home,
                    receiver,
                    key,
                } => {
                    let key = match self.machine.borrow_mut().observable_property_key(key) {
                        Ok(key) => key,
                        Err(failure) => break 'result self.fail(failure),
                    };
                    let result = self.machine.borrow_mut().get_super(home, receiver, &key);
                    self.eval_result(result)
                }
                HelperCall::SetSuper {
                    home,
                    receiver,
                    key,
                    value,
                } => {
                    let key = match self.machine.borrow_mut().observable_property_key(key) {
                        Ok(key) => key,
                        Err(failure) => break 'result self.fail(failure),
                    };
                    let outcome = self
                        .machine
                        .borrow_mut()
                        .set_super(home, receiver, key, value);
                    match outcome {
                        Ok(SetOutcome::Done) => HelperResult::normal(Value::UNDEFINED),
                        Ok(SetOutcome::Setter(setter)) => {
                            match self.invoke_callee(setter, receiver, &[value], Value::UNDEFINED) {
                                InvokeOutcome::Value(_) => HelperResult::normal(Value::UNDEFINED),
                                other => self.outcome_result(other),
                            }
                        }
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::ImportAttributes {
                    specifier,
                    attributes,
                } => {
                    let result = self.machine.borrow_mut().import_namespace_with_attributes(
                        module,
                        ConstantId::new(specifier),
                        attributes,
                    );
                    self.eval_result(result)
                }
                HelperCall::ImportDynamicAttributes {
                    specifier,
                    attributes,
                } => {
                    let result = self
                        .machine
                        .borrow_mut()
                        .import_dynamic_expression_with_attributes(module, specifier, attributes);
                    self.eval_result(result)
                }
                HelperCall::CopyDataProperties {
                    target,
                    source,
                    excluded,
                } => {
                    let result = self
                        .machine
                        .borrow_mut()
                        .copy_data_properties(target, source, excluded);
                    match result {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::GetTemplateObject { cooked, raw } => {
                    let site = {
                        let activations = self.activations.borrow();
                        let Some(activation) = activations.last() else {
                            break 'result self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            });
                        };
                        (
                            activation.target.module.get(),
                            activation.target.function.get(),
                            frame.pc(),
                        )
                    };
                    let result = self
                        .machine
                        .borrow_mut()
                        .template_object_at(site, cooked, raw);
                    self.eval_result(result)
                }
                HelperCall::RequireGlobalBinding { name } => {
                    let required = self
                        .machine
                        .borrow_mut()
                        .require_global_binding(module, ConstantId::new(name));
                    match required {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::ThrowIntrinsicError { kind, message } => {
                    let Some(kind) = IntrinsicErrorKind::from_selector(kind) else {
                        break 'result self.fatal(RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        });
                    };
                    let failure = self.machine.borrow_mut().throw_intrinsic_error(
                        module,
                        kind,
                        ConstantId::new(message),
                    );
                    self.fail(failure)
                }
                HelperCall::Call { .. }
                | HelperCall::Construct { .. }
                | HelperCall::ConstructWithNewTarget { .. } => {
                    unreachable!("`dispatch` runs a call outside this frame")
                }
                HelperCall::Import { specifier } => self.import_namespace(module, specifier),
                HelperCall::LoadImportMeta => {
                    let result = self.machine.borrow_mut().load_import_meta(module);
                    match result {
                        Ok(value) => HelperResult::normal(value),
                        Err(kind) => self.fatal(kind),
                    }
                }
                HelperCall::ImportDynamic { specifier } => {
                    let result = self
                        .machine
                        .borrow_mut()
                        .import_dynamic_expression(module, specifier);
                    self.eval_result(result)
                }
                HelperCall::Truthy { value } => {
                    HelperResult::normal(Value::boolean(self.machine.borrow().truthy(value)))
                }
                HelperCall::ResumeValue => {
                    match self
                        .activations
                        .borrow()
                        .last()
                        .and_then(|a| a.pending_resume)
                    {
                        Some(GeneratorCompletion::Throw { value, origin }) => {
                            self.pending_throw.set(Some(PendingThrow { value, origin }));
                            HelperResult::throw(value)
                        }
                        Some(completion) => self.validated(completion.value()),
                        None => self.fatal(RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        }),
                    }
                }
                HelperCall::ResumeMode => {
                    match self
                        .activations
                        .borrow_mut()
                        .last_mut()
                        .and_then(|a| a.pending_resume.take())
                    {
                        Some(completion) => self.validated(Value::int32(completion.mode())),
                        None => self.fatal(RuntimeErrorKind::InvalidValue {
                            value: Value::UNDEFINED,
                        }),
                    }
                }
                HelperCall::LoadGlobal { name } => {
                    let resolved = self
                        .machine
                        .borrow_mut()
                        .load_global(module, ConstantId::new(name));
                    match resolved {
                        Ok(Some(value)) => self.validated(value),
                        Ok(None) => {
                            self.pending_throw.set(Some(PendingThrow {
                                value: Value::UNDEFINED,
                                origin: ThrowOrigin::ReferenceError {
                                    operation: "global is not defined",
                                },
                            }));
                            HelperResult::throw(Value::UNDEFINED)
                        }
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::StoreGlobal { name, value } => {
                    let sloppy = self.running_is_sloppy();
                    let stored = self.machine.borrow_mut().store_global(
                        module,
                        ConstantId::new(name),
                        value,
                        sloppy,
                    );
                    match stored {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::TypeOfGlobal { name } => {
                    let resolved = self
                        .machine
                        .borrow_mut()
                        .load_global(module, ConstantId::new(name));
                    let text = match resolved {
                        Ok(Some(value)) => EcmaString::encode(self.machine.borrow().type_of(value)),
                        Ok(None) => EcmaString::encode("undefined"),
                        Err(failure) => break 'result self.fail(failure),
                    };
                    self.allocated(HeapEntry::String(text))
                }
                HelperCall::LoadThis => self.load_this(),
                HelperCall::LoadArguments => self.load_arguments(),
                HelperCall::LoadNewTarget => HelperResult::normal(
                    self.activations
                        .borrow()
                        .last()
                        .map_or(Value::UNDEFINED, |activation| activation.new_target),
                ),
                HelperCall::ArrayPush { array, value } => {
                    let result = self.machine.borrow_mut().array_push(array, value);
                    match result {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::ArrayExtend { array, iterable } => {
                    let outcome = self.array_extend_active(array, iterable);
                    self.outcome_result(outcome)
                }
                HelperCall::ObjectSpread { target, source } => {
                    let result = self.machine.borrow_mut().object_spread(target, source);
                    match result {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::SetPrototype { object, prototype } => {
                    let result = self.machine.borrow_mut().set_prototype(object, prototype);
                    match result {
                        Ok(()) => HelperResult::normal(Value::UNDEFINED),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::CreatePrivateName { description } => {
                    let description = self.constant_text(module, description);
                    self.allocated(HeapEntry::PrivateName { description })
                }
                HelperCall::CreateRegExp { pattern, flags } => {
                    let pattern = self.constant_text(module, pattern);
                    let flags = self.constant_text(module, flags);
                    let prototype = self.machine.borrow().intrinsics.regexp_prototype();
                    let properties = {
                        let mut borrowed = self.machine.borrow_mut();
                        let machine: &mut Machine<'_, H> = &mut borrowed;
                        crate::intrinsics::builtins::initial_regexp_properties(
                            &mut machine.atoms,
                            &mut machine.shapes,
                        )
                    };
                    self.allocated(HeapEntry::RegExp {
                        pattern,
                        flags,
                        properties,
                        prototype: Some(prototype),
                        extensible: true,
                    })
                }
                HelperCall::GetIterator { src, kind } => match iterator_kind_from_selector(kind) {
                    Some(kind) => self.outcome_result(self.get_iterator_active(src, kind)),
                    None => self.fatal(RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    }),
                },
                HelperCall::IteratorNext {
                    iterator,
                    done_reg,
                    value_reg,
                } => match self.iterator_next_active(iterator) {
                    Ok((done, value)) => {
                        let wrote_done = frame.try_set_register(done_reg, Value::boolean(done));
                        let wrote_value = frame.try_set_register(value_reg, value);
                        if wrote_done && wrote_value {
                            HelperResult::normal(Value::UNDEFINED)
                        } else {
                            self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            })
                        }
                    }
                    Err(outcome) => self.outcome_result(outcome),
                },
                HelperCall::IteratorStep { iterator } => {
                    match self.iterator_step_active(iterator) {
                        Ok(result) => HelperResult::normal(result),
                        Err(outcome) => self.outcome_result(outcome),
                    }
                }
                HelperCall::IteratorResult {
                    result,
                    done_reg,
                    value_reg,
                } => match self.iterator_result_active(result) {
                    Ok((done, value)) => {
                        let wrote_done = frame.try_set_register(done_reg, Value::boolean(done));
                        let wrote_value = frame.try_set_register(value_reg, value);
                        if wrote_done && wrote_value {
                            HelperResult::normal(Value::UNDEFINED)
                        } else {
                            self.fatal(RuntimeErrorKind::InvalidValue {
                                value: Value::UNDEFINED,
                            })
                        }
                    }
                    Err(outcome) => self.outcome_result(outcome),
                },
                HelperCall::IteratorClose {
                    iterator,
                    mode,
                    called_reg,
                } => match self.close_iterator_active(frame, iterator, mode, called_reg) {
                    Ok(result) => HelperResult::normal(result),
                    Err(outcome) => self.outcome_result(outcome),
                },
                HelperCall::RequireCloseResult { result, called } => {
                    if called == Value::TRUE && !self.machine.borrow().is_object(result) {
                        self.fail(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "iterator.return() returned a non-object",
                        }))
                    } else {
                        HelperResult::normal(Value::UNDEFINED)
                    }
                }
                HelperCall::DisposeCapture {
                    src,
                    hint,
                    kind_reg,
                } => match self.dispose_capture_active(src, hint) {
                    Ok((method, kind)) if frame.try_set_register(kind_reg, Value::int32(kind)) => {
                        HelperResult::normal(method)
                    }
                    Ok(_) => self.fatal(RuntimeErrorKind::InvalidValue {
                        value: Value::UNDEFINED,
                    }),
                    Err(outcome) => self.outcome_result(outcome),
                },
                HelperCall::SuppressError { error, suppressed } => {
                    let result = self
                        .machine
                        .borrow_mut()
                        .make_suppressed_error(error, suppressed);
                    match result {
                        Ok(value) => self.validated(value),
                        Err(failure) => self.fail(failure),
                    }
                }
                HelperCall::Export { .. } => {
                    self.fail(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "export outside an engine-owned module registry",
                    }))
                }
                HelperCall::ArrayGetNumber { array, index } => {
                    let element = self.machine.borrow().array_element_number(array, index);
                    match element {
                        Some(value) => HelperResult::normal(value),
                        None => {
                            self.machine.borrow_mut().refund_fuel(1);
                            HelperResult {
                                tag: CompletionTag::FatalTrap,
                                value: Value::int32(bamts_native::TRAP_SPECULATION),
                            }
                        }
                    }
                }
                HelperCall::ArraySetNumber {
                    array,
                    index,
                    value,
                } => {
                    let updated = self
                        .machine
                        .borrow_mut()
                        .set_array_element_number(array, index, value);
                    match updated {
                        Some(()) => HelperResult::normal(Value::UNDEFINED),
                        None => {
                            self.machine.borrow_mut().refund_fuel(1);
                            HelperResult {
                                tag: CompletionTag::FatalTrap,
                                value: Value::int32(bamts_native::TRAP_SPECULATION),
                            }
                        }
                    }
                }
                HelperCall::ConsumeFuel { .. } => HelperResult::normal(Value::UNDEFINED),
            }
        }
    }
}
