use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn define_accessor(
        &mut self,
        object: Value,
        key: PropertyKey,
        accessor: Value,
        kind: AccessorKind,
    ) -> Result<(), EvalFailure> {
        match self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            Some(index) => {
                if let PropertyKey::Named(name) = &key
                    && typedarray::typed_array_index(self.atoms.resolve(*name)).is_some()
                    && matches!(self.heap[index], HeapEntry::TypedArray { .. })
                {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "define accessor on typed array index",
                    }));
                }
                let growth = match &self.heap[index] {
                    HeapEntry::Object {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Generator {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::AsyncGenerator {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::AsyncFromSync {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Script {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Array {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Function {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::NativeFunction {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::RegExp {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Date {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Temporal {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Intl {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::BuiltinIterator {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Collection {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::TypedArray {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::ArrayBuffer {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::SharedArrayBuffer {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::DataView {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::Promise {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::WeakRef {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::FinalizationRegistry {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::DisposableStack {
                        properties,
                        extensible,
                        ..
                    }
                    | HeapEntry::ProxyRevoker {
                        properties,
                        extensible,
                        ..
                    } => {
                        let existing = properties.get(&self.shapes, &key);
                        if existing.is_some_and(|property| !property.configurable())
                            || (existing.is_none() && !extensible)
                        {
                            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "define accessor on non-configurable object",
                            }));
                        }
                        match existing {
                            None => key
                                .charge_bytes(&self.atoms)
                                .saturating_add(std::mem::size_of::<Value>()),
                            Some(Property::Data { .. }) => std::mem::size_of::<Value>(),
                            Some(Property::Accessor { .. }) => 0,
                        }
                    }
                    _ => {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "define accessor on primitive",
                        }));
                    }
                };
                self.charge_slot(index, growth)
                    .map_err(EvalFailure::Runtime)?;
                let properties = match &mut self.heap[index] {
                    HeapEntry::Object { properties, .. }
                    | HeapEntry::Generator { properties, .. }
                    | HeapEntry::AsyncGenerator { properties, .. }
                    | HeapEntry::AsyncFromSync { properties, .. }
                    | HeapEntry::Script { properties, .. }
                    | HeapEntry::Array { properties, .. }
                    | HeapEntry::Function { properties, .. }
                    | HeapEntry::NativeFunction { properties, .. }
                    | HeapEntry::RegExp { properties, .. }
                    | HeapEntry::Date { properties, .. }
                    | HeapEntry::Temporal { properties, .. }
                    | HeapEntry::Intl { properties, .. }
                    | HeapEntry::BuiltinIterator { properties, .. }
                    | HeapEntry::Collection { properties, .. }
                    | HeapEntry::TypedArray { properties, .. }
                    | HeapEntry::ArrayBuffer { properties, .. }
                    | HeapEntry::SharedArrayBuffer { properties, .. }
                    | HeapEntry::DataView { properties, .. }
                    | HeapEntry::Promise { properties, .. }
                    | HeapEntry::WeakRef { properties, .. }
                    | HeapEntry::FinalizationRegistry { properties, .. }
                    | HeapEntry::ProxyRevoker { properties, .. }
                    | HeapEntry::DisposableStack { properties, .. } => properties,
                    _ => unreachable!("validated object cannot change heap entry kind"),
                };
                match properties.get_mut(&self.shapes, &key) {
                    Some(Property::Accessor { getter, setter, .. }) => {
                        if kind.is_getter() {
                            *getter = Some(accessor);
                        } else {
                            *setter = Some(accessor);
                        }
                    }
                    Some(Property::Data { .. }) | None => {
                        let (getter, setter) = if kind.is_getter() {
                            (Some(accessor), None)
                        } else {
                            (None, Some(accessor))
                        };
                        properties.insert(
                            &mut self.shapes,
                            key,
                            Property::Accessor {
                                getter,
                                setter,
                                enumerable: kind.is_enumerable(),
                                configurable: true,
                            },
                        );
                    }
                }
                Ok(())
            }
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "define accessor on host object",
            })),
        }
    }

    pub(crate) fn internal_delete(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<bool, EvalFailure> {
        if !matches!(key, PropertyKey::Private(_)) && self.heap_entry_is_proxy_value(object) {
            return self.with_proxy_dispatch(|machine| {
                crate::builtins::proxy::delete(machine, object, key)
            });
        }
        match self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            Some(index) => {
                let boxed = self.boxed_string(index);
                if boxed.is_some_and(|text| string_own_get(&text, &self.atoms, key).is_some()) {
                    return Ok(false);
                }
                self.reify_function_properties(index)?;
                if let PropertyKey::Named(name) = key
                    && let Some(typed_index) =
                        typedarray::typed_array_index(self.atoms.resolve(*name))
                    && matches!(self.heap[index], HeapEntry::TypedArray { .. })
                {
                    let view = self.value_for_runtime_index(index)?;
                    let bounds = typedarray::typed_array_bounds(self, view)?;
                    return Ok(typed_index.is_none_or(|offset| {
                        bounds.out_of_bounds || offset >= bounds.element_length
                    }));
                }
                let (released, hole_store) = match &mut self.heap[index] {
                    HeapEntry::Object { properties, .. }
                    | HeapEntry::Generator { properties, .. }
                    | HeapEntry::AsyncGenerator { properties, .. }
                    | HeapEntry::AsyncFromSync { properties, .. }
                    | HeapEntry::Script { properties, .. }
                    | HeapEntry::Function { properties, .. }
                    | HeapEntry::NativeFunction { properties, .. }
                    | HeapEntry::RegExp { properties, .. }
                    | HeapEntry::Date { properties, .. }
                    | HeapEntry::Temporal { properties, .. }
                    | HeapEntry::Intl { properties, .. }
                    | HeapEntry::BuiltinIterator { properties, .. }
                    | HeapEntry::Collection { properties, .. }
                    | HeapEntry::TypedArray { properties, .. }
                    | HeapEntry::ArrayBuffer { properties, .. }
                    | HeapEntry::SharedArrayBuffer { properties, .. }
                    | HeapEntry::DataView { properties, .. }
                    | HeapEntry::Promise { properties, .. }
                    | HeapEntry::WeakRef { properties, .. }
                    | HeapEntry::FinalizationRegistry { properties, .. }
                    | HeapEntry::DisposableStack { properties, .. }
                    | HeapEntry::ProxyRevoker { properties, .. }
                    | HeapEntry::Timeout { properties, .. } => {
                        let Some(property) = properties.get(&self.shapes, key) else {
                            return Ok(true);
                        };
                        if !property.configurable() {
                            return Ok(false);
                        }
                        let released = key
                            .charge_bytes(&self.atoms)
                            .saturating_add(property.charge_bytes());
                        properties.remove(&self.shapes, key);
                        (released, None)
                    }
                    HeapEntry::Proxy { .. } => (0, None),
                    HeapEntry::Array {
                        elements,
                        properties,
                        ..
                    } => {
                        if let Some(property) = properties.get(&self.shapes, key) {
                            if !property.configurable() {
                                return Ok(false);
                            }
                            let released = key
                                .charge_bytes(&self.atoms)
                                .saturating_add(property.charge_bytes());
                            properties.remove(&self.shapes, key);
                            (released, None)
                        } else {
                            let mut hole_store = None;
                            if let PropertyKey::Named(name) = key {
                                if self.atoms.eq_ascii(*name, "length") {
                                    return Ok(false);
                                }
                                if let Some(offset) = self.atoms.array_index(*name)
                                    && elements.get(offset as usize).is_some()
                                {
                                    hole_store = Some(offset as usize);
                                }
                            }
                            (0, hole_store)
                        }
                    }
                    // An environment variable is always configurable, so this
                    // succeeds whether or not the variable was set, as in Node.
                    HeapEntry::ProcessEnv { .. } => {
                        if let PropertyKey::Named(name) = key
                            && let Some(name) = self.atoms.utf8(*name)
                        {
                            self.host.delete_env(name);
                        }
                        return Ok(true);
                    }
                    HeapEntry::String(_)
                    | HeapEntry::Rope { .. }
                    | HeapEntry::BigInt(_)
                    | HeapEntry::Symbol { .. }
                    | HeapEntry::PrivateName { .. }
                    | HeapEntry::Iterator { .. }
                    | HeapEntry::PromiseResolver { .. }
                    | HeapEntry::PromiseAll { .. }
                    | HeapEntry::AsyncActivation { .. }
                    | HeapEntry::PromiseAllElement { .. }
                    | HeapEntry::HashState { .. } => return Ok(true),
                    HeapEntry::ModuleNamespace { .. }
                    | HeapEntry::ExternalModuleNamespace { .. } => return Ok(false),
                    HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
                };
                if let Some(offset) = hole_store {
                    self.store_element(index, offset, Value::HOLE);
                }
                self.refund_slot(index, released);
                Ok(true)
            }
            None => Ok(true),
        }
    }

    pub(crate) fn internal_has_property(
        &mut self,
        object: Value,
        key: &PropertyKey,
    ) -> Result<bool, EvalFailure> {
        match self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            Some(index) => {
                if !matches!(key, PropertyKey::Private(_))
                    && matches!(self.heap[index], HeapEntry::Proxy { .. })
                {
                    return self.with_proxy_dispatch(|machine| {
                        crate::builtins::proxy::has_property(machine, object, key)
                    });
                }
                if matches!(self.heap[index], HeapEntry::ProcessEnv { .. }) {
                    let PropertyKey::Named(name) = key else {
                        return Ok(false);
                    };
                    return Ok(self
                        .atoms
                        .utf8(*name)
                        .is_some_and(|name| self.host.env(name).is_some()));
                }
                if matches!(key, PropertyKey::Private(_)) {
                    return Ok(self.own_get(index, key).is_some());
                }
                let mut node = index;
                let mut guard = 0;
                loop {
                    if matches!(self.heap[node], HeapEntry::Proxy { .. }) {
                        return self
                            .internal_has_property(self.value_for_runtime_index(node)?, key);
                    }
                    if self.own_get(node, key).is_some() {
                        return Ok(true);
                    }
                    match self.prototype_index(node)? {
                        Some(next) => {
                            node = next;
                            guard += 1;
                            if guard > self.heap.len() + 1 {
                                return Ok(false);
                            }
                        }
                        None => return Ok(false),
                    }
                }
            }
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "in",
            })),
        }
    }

    // ---- aggregates & prototypes ------------------------------------------

    pub(crate) fn array_push(&mut self, array: Value, value: Value) -> Result<(), EvalFailure> {
        match self.runtime_slot(array).map_err(EvalFailure::Runtime)? {
            Some(index) => {
                let (offset, extensible, length_writable) = match &self.heap[index] {
                    HeapEntry::Array {
                        elements,
                        extensible,
                        length_writable,
                        ..
                    } => (elements.len(), *extensible, *length_writable),
                    _ => {
                        return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "push on non-array",
                        }));
                    }
                };
                if !length_writable {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "push beyond non-writable array length",
                    }));
                }
                if !extensible {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "add property to non-extensible object",
                    }));
                }
                if offset >= u32::MAX as usize {
                    return Err(EvalFailure::Throw(ThrowOrigin::RangeError {
                        operation: "push beyond maximum array length",
                    }));
                }
                self.charge_slot(index, std::mem::size_of::<Value>())
                    .map_err(EvalFailure::Runtime)?;
                self.store_element(index, offset, value);
                Ok(())
            }
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "push on non-array",
            })),
        }
    }

    pub(super) fn array_extend(
        &mut self,
        array: Value,
        iterable: Value,
    ) -> Result<(), EvalFailure> {
        self.with_temporaries(|machine| {
            let iterator = machine.create_iterator(iterable, IteratorKind::Sync)?;
            loop {
                let (done, value) = machine.iterator_next(iterator)?;
                if done {
                    return Ok(());
                }
                machine.array_push(array, value)?;
            }
        })
    }

    pub(super) fn object_spread(
        &mut self,
        target: Value,
        source: Value,
    ) -> Result<(), EvalFailure> {
        self.with_temporaries(|machine| machine.spread_properties(target, source))
    }

    pub(super) fn spread_properties(
        &mut self,
        target: Value,
        source: Value,
    ) -> Result<(), EvalFailure> {
        let target_index = match self.runtime_slot(target).map_err(EvalFailure::Runtime)? {
            Some(index)
                if matches!(
                    self.heap[index],
                    HeapEntry::Object { .. }
                        | HeapEntry::Generator { .. }
                        | HeapEntry::AsyncGenerator { .. }
                        | HeapEntry::Script { .. }
                        | HeapEntry::Array { .. }
                        | HeapEntry::Promise { .. }
                ) =>
            {
                index
            }
            _ => {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "object spread target is not an object",
                }));
            }
        };
        let keys = self.internal_own_property_keys(source)?;
        for key in keys {
            if !self.own_property_is_enumerable(source, &key)? {
                continue;
            }
            let value = self.get_property_key(source, &key)?;
            self.set_own_data(target_index, key, value)?;
        }
        Ok(())
    }

    pub(crate) fn copy_data_properties(
        &mut self,
        target: Value,
        source: Value,
        excluded: Value,
    ) -> Result<(), EvalFailure> {
        if !self.is_object(target) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "object rest target is not an object",
            }));
        }
        let excluded_keys = self.excluded_property_keys(excluded)?;
        for key in self.internal_own_property_keys(source)? {
            if excluded_keys.contains(&key) {
                continue;
            }
            if !self.own_property_is_enumerable(source, &key)? {
                continue;
            }
            let value = self.get_property_key(source, &key)?;
            // CreateDataPropertyOrThrow: [[DefineOwnProperty]] with a full
            // data descriptor; a proxy target observes the defineProperty
            // trap and a false is fatal.
            if !self.internal_define_own_property(
                target,
                key,
                crate::builtins::property_descriptor::PropertyDescriptor {
                    value: Some(value),
                    writable: Some(true),
                    enumerable: Some(true),
                    configurable: Some(true),
                    ..Default::default()
                },
            )? {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "cannot create property on non-extensible target",
                }));
            }
        }
        Ok(())
    }

    pub(super) fn excluded_property_keys(
        &mut self,
        excluded: Value,
    ) -> Result<Vec<PropertyKey>, EvalFailure> {
        let Some(index) = self.runtime_slot(excluded).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "object rest excluded keys is not an array",
            }));
        };
        let HeapEntry::Array { elements, .. } = &self.heap[index] else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "object rest excluded keys is not an array",
            }));
        };
        let elements = elements.clone();
        let mut keys = Vec::with_capacity(elements.len());
        for element in elements {
            if element != Value::HOLE {
                keys.push(self.property_key_from_value(element)?);
            }
        }
        Ok(keys)
    }

    pub(crate) fn template_object(
        &mut self,
        cooked: Value,
        raw: Value,
    ) -> Result<Value, EvalFailure> {
        let site = {
            let frame = self
                .frames
                .last()
                .expect("template object executes inside a frame");
            (frame.module.get(), frame.function as u32, frame.pc as u32)
        };
        self.template_object_at(site, cooked, raw)
    }

    pub(crate) fn template_object_at(
        &mut self,
        site: (u32, u32, u32),
        cooked: Value,
        raw: Value,
    ) -> Result<Value, EvalFailure> {
        let cache_index = self
            .runtime_slot(self.template_objects)
            .map_err(EvalFailure::Runtime)?
            .expect("template object cache is an engine array");
        if let Some(offset) = self.template_sites.get(&site) {
            let HeapEntry::Array { elements, .. } = &self.heap[cache_index] else {
                unreachable!("template object cache is an engine array");
            };
            return Ok(elements[*offset]);
        }
        for array in [cooked, raw] {
            let Some(index) = self.runtime_slot(array).map_err(EvalFailure::Runtime)? else {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "template strings is not an array",
                }));
            };
            if !matches!(self.heap[index], HeapEntry::Array { .. }) {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "template strings is not an array",
                }));
            }
        }
        let raw_key = PropertyKey::Named(self.intern_str("raw"));
        self.define_descriptor(
            cooked,
            raw_key,
            Property::Data {
                value: raw,
                writable: false,
                enumerable: false,
                configurable: false,
            },
        )?;
        self.freeze_template_array(raw)?;
        self.freeze_template_array(cooked)?;
        let HeapEntry::Array { elements, .. } = &self.heap[cache_index] else {
            unreachable!("template object cache is an engine array");
        };
        let offset = elements.len();
        self.array_push(self.template_objects, cooked)?;
        self.template_sites.insert(site, offset);
        Ok(cooked)
    }

    pub(super) fn freeze_template_array(&mut self, array: Value) -> Result<(), EvalFailure> {
        let index = self
            .runtime_slot(array)
            .map_err(EvalFailure::Runtime)?
            .ok_or(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "template strings is not an array",
            }))?;
        let HeapEntry::Array {
            properties,
            extensible,
            length_writable,
            ..
        } = &mut self.heap[index]
        else {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "template strings is not an array",
            }));
        };
        *extensible = false;
        *length_writable = false;
        properties.for_each_property_mut(|property| match property {
            Property::Data {
                writable,
                configurable,
                ..
            } => {
                *writable = false;
                *configurable = false;
            }
            Property::Accessor { configurable, .. } => *configurable = false,
        });
        Ok(())
    }

    pub(super) fn set_prototype(
        &mut self,
        object: Value,
        prototype: Value,
    ) -> Result<(), EvalFailure> {
        let prototype = match self.runtime_slot(prototype).map_err(EvalFailure::Runtime)? {
            Some(_) => Some(prototype),
            None => match prototype.decode() {
                Some(Decoded::Null) => None,
                Some(Decoded::HeapRef(_)) => Some(prototype),
                _ => {
                    return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "set prototype to non-object",
                    }));
                }
            },
        };
        match self.runtime_slot(object).map_err(EvalFailure::Runtime)? {
            Some(index) => match &mut self.heap[index] {
                HeapEntry::Object {
                    prototype: slot, ..
                }
                | HeapEntry::Generator {
                    prototype: slot, ..
                }
                | HeapEntry::AsyncGenerator {
                    prototype: slot, ..
                }
                | HeapEntry::Script {
                    prototype: slot, ..
                }
                | HeapEntry::Array {
                    prototype: slot, ..
                }
                | HeapEntry::Function {
                    prototype: slot, ..
                }
                | HeapEntry::RegExp {
                    prototype: slot, ..
                }
                | HeapEntry::Date {
                    prototype: slot, ..
                }
                | HeapEntry::Temporal {
                    prototype: slot, ..
                }
                | HeapEntry::Intl {
                    prototype: slot, ..
                }
                | HeapEntry::BuiltinIterator {
                    prototype: slot, ..
                }
                | HeapEntry::Collection {
                    prototype: slot, ..
                }
                | HeapEntry::TypedArray {
                    prototype: slot, ..
                }
                | HeapEntry::ArrayBuffer {
                    prototype: slot, ..
                }
                | HeapEntry::SharedArrayBuffer {
                    prototype: slot, ..
                }
                | HeapEntry::DataView {
                    prototype: slot, ..
                }
                | HeapEntry::Promise {
                    prototype: slot, ..
                }
                | HeapEntry::WeakRef {
                    prototype: slot, ..
                }
                | HeapEntry::FinalizationRegistry {
                    prototype: slot, ..
                }
                | HeapEntry::DisposableStack {
                    prototype: slot, ..
                }
                | HeapEntry::ProcessEnv {
                    prototype: slot, ..
                }
                | HeapEntry::Timeout {
                    prototype: slot, ..
                }
                | HeapEntry::NativeFunction {
                    prototype: slot, ..
                } => {
                    *slot = prototype;
                    Ok(())
                }
                _ => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "set prototype on primitive",
                })),
            },
            None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "set prototype on host object",
            })),
        }
    }

    /// Calls a generator function. When its parameters can run code, the
    /// compiler ended its prologue with a `Suspend`, and running to that point
    /// now lets a throw from a parameter reach the caller.
    pub(crate) fn start_generator(
        &mut self,
        start: GeneratorStart,
        flags: bamts_bytecode::FunctionFlags,
    ) -> Result<Value, EvalFailure> {
        if flags.is_async {
            let generator = self
                .create_async_generator(start)
                .map_err(EvalFailure::Runtime)?;
            if flags.binds_at_call {
                self.run_async_generator_prologue(generator)?;
            }
            return Ok(generator);
        }
        let generator = self.create_generator(start).map_err(EvalFailure::Runtime)?;
        if flags.binds_at_call {
            self.resume_generator(generator, GeneratorCompletion::Normal(Value::UNDEFINED))?;
        }
        Ok(generator)
    }

    /// Runs an async generator to the `Suspend` that ends its prologue. No
    /// request is queued yet, so the stop settles nothing; the first request
    /// resumes it the way any later one resumes a `yield`.
    pub(super) fn run_async_generator_prologue(
        &mut self,
        generator: Value,
    ) -> Result<(), EvalFailure> {
        let AsyncGeneratorState::SuspendedStart(start) =
            self.take_async_generator_state(generator)?
        else {
            unreachable!("a new async generator is suspended at its start")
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
        let step = pushed.and_then(|()| self.drive_async_generator_activation(stop_depth, None));
        match step {
            Ok(AsyncGeneratorStep::Yield { activation, .. }) => self
                .replace_async_generator_state(
                    generator,
                    AsyncGeneratorState::SuspendedYield(activation),
                )
                .map_err(EvalFailure::Runtime),
            Ok(AsyncGeneratorStep::Throw { value, origin }) => {
                self.complete_async_generator(generator)?;
                Err(EvalFailure::ThrowValueOrigin { value, origin })
            }
            Ok(AsyncGeneratorStep::Await { .. } | AsyncGeneratorStep::Return(_)) => {
                unreachable!("parameters cannot await, and the prologue ends at a Suspend")
            }
            Err(failure) => {
                self.complete_async_generator(generator)?;
                Err(failure)
            }
        }
    }

    pub(crate) fn create_generator(
        &mut self,
        start: GeneratorStart,
    ) -> Result<Value, RuntimeErrorKind> {
        self.allocate(HeapEntry::Generator {
            state: GeneratorState::SuspendedStart(start),
            properties: PropertyMap::default(),
            prototype: Some(self.intrinsics.builtins.generator_prototype()),
            extensible: true,
        })
    }

    pub(super) fn resume_generator(
        &mut self,
        generator: Value,
        completion: GeneratorCompletion,
    ) -> Result<Value, EvalFailure> {
        if self.stack_overflows() {
            return Err(EvalFailure::Throw(STACK_OVERFLOW));
        }
        let operation =
            crate::vm::generator_async::prepare_generator_operation(self, generator, completion)?;
        let stop_depth = self.frames.len();
        let return_to = self.frames.last().map(|frame| ReturnTo {
            destination: None,
            call_pc: frame.pc,
            constructed: None,
        });
        let prepared = match operation {
            crate::vm::generator_async::PreparedGeneratorOperation::Start { start, .. } => self
                .push_frame(ActivationRequest {
                    target: start.target,
                    captures: &start.captures,
                    context: start.context,
                    this_value: start.this_value,
                    new_target: start.new_target,
                    arguments: &start.args,
                    return_to,
                })
                .map_err(|error| EvalFailure::Runtime(error.kind)),
            crate::vm::generator_async::PreparedGeneratorOperation::Resume {
                activation,
                completion,
            } => self.push_resumed_generator_frame(activation, completion, return_to),
            crate::vm::generator_async::PreparedGeneratorOperation::Complete(value) => {
                return self.iterator_result(value, true);
            }
            crate::vm::generator_async::PreparedGeneratorOperation::Raise { value, origin } => {
                return Err(EvalFailure::ThrowValueOrigin { value, origin });
            }
        };
        if let Err(failure) = prepared {
            self.settle_generator_completed(generator)?;
            return Err(failure);
        }
        let resumed = self.run_generator_activation(stop_depth)?;
        match resumed {
            GeneratorResume::Yield { value, activation } => {
                self.settle_generator_yield(generator, value, activation)
            }
            GeneratorResume::Return(value) => {
                self.settle_generator_completed(generator)?;
                self.iterator_result(value, true)
            }
            GeneratorResume::Throw { value, origin } => {
                self.settle_generator_completed(generator)?;
                Err(EvalFailure::ThrowValueOrigin { value, origin })
            }
        }
    }

    pub(super) fn push_resumed_generator_frame(
        &mut self,
        activation: SuspendedActivation,
        completion: GeneratorCompletion,
        return_to: Option<ReturnTo>,
    ) -> Result<(), EvalFailure> {
        if self.call_depth_exhausted() {
            self.release_suspended_activation_registers(activation.registers.len());
            return Err(EvalFailure::Runtime(RuntimeErrorKind::CallDepthExceeded {
                limit: self.limits.max_call_depth,
            }));
        }
        let suspend_pc = activation
            .resume_token
            .checked_sub(1)
            .expect("suspended generator token is nonzero") as usize;
        let instruction = self.module_code(activation.target.module).functions()
            [activation.target.function.get() as usize]
            .code()[suspend_pc];
        let (dst, resume, mode) = match instruction {
            Instruction::Suspend {
                dst,
                src: _,
                resume,
                mode,
            } => (dst, resume, Some(mode)),
            Instruction::Await {
                dst,
                src: _,
                resume,
            } => (dst, resume, None),
            _ => unreachable!("generator resume token names a suspension instruction"),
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
        frame.registers[dst.get() as usize] = completion.value();
        if let Some(mode) = mode {
            frame.registers[mode.get() as usize] = Value::int32(completion.mode());
        }
        frame.outer_context = std::mem::replace(&mut self.context_global, frame.context);
        self.frames.push(frame);
        Ok(())
    }

    pub(super) fn run_generator_activation(
        &mut self,
        stop_depth: usize,
    ) -> Result<GeneratorResume, EvalFailure> {
        self.last_completion = None;
        self.pending_generator_resume = None;
        self.callback_boundaries.push(stop_depth);
        self.generator_boundaries.push(stop_depth);
        let result = self.run_loop(stop_depth);
        self.generator_boundaries
            .pop()
            .expect("generator execution owns its suspend boundary");
        self.callback_boundaries
            .pop()
            .expect("generator execution owns its unwind boundary");

        match result {
            Ok(Some(execution)) => Ok(GeneratorResume::Return(execution.value)),
            Ok(None) => {
                if let Some(resume) = self.pending_generator_resume.take() {
                    return Ok(resume);
                }
                let value = self.last_completion.take().unwrap_or(Value::UNDEFINED);
                Ok(GeneratorResume::Return(value))
            }
            Err(error) => {
                self.unwind_frames_to(stop_depth);
                match error.kind {
                    RuntimeErrorKind::UncaughtThrow { value, origin, .. } => {
                        Ok(GeneratorResume::Throw { value, origin })
                    }
                    kind => Err(EvalFailure::Runtime(kind)),
                }
            }
        }
    }

    pub(crate) fn settle_generator_yield(
        &mut self,
        generator: Value,
        value: Value,
        activation: SuspendedActivation,
    ) -> Result<Value, EvalFailure> {
        let register_count = activation.registers.len();
        let result = match self.iterator_result(value, false) {
            Ok(result) => result,
            Err(failure) => {
                self.release_suspended_activation_registers(register_count);
                self.replace_executing_generator(generator, GeneratorState::Completed)?;
                return Err(failure);
            }
        };
        if let Err(failure) =
            self.replace_executing_generator(generator, GeneratorState::Suspended(activation))
        {
            self.release_suspended_activation_registers(register_count);
            return Err(failure);
        }
        Ok(result)
    }

    pub(crate) fn settle_generator_completed(
        &mut self,
        generator: Value,
    ) -> Result<(), EvalFailure> {
        self.replace_executing_generator(generator, GeneratorState::Completed)
    }

    pub(super) fn replace_executing_generator(
        &mut self,
        generator: Value,
        next: GeneratorState,
    ) -> Result<(), EvalFailure> {
        let Some(index) = self.runtime_slot(generator).map_err(EvalFailure::Runtime)? else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        let HeapEntry::Generator { state, .. } = &mut self.heap[index] else {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        };
        if !matches!(state, GeneratorState::Executing) {
            return Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value: generator,
            }));
        }
        *state = next;
        Ok(())
    }

    /// Starts an ordinary async function: creates the implicit result Promise,
    /// drives the body synchronously to its first `await` or completion under a
    /// detached suspend boundary, and returns the Promise. A `return` resolves
    /// it and an escaping throw rejects it; a runtime limit failure stays fatal.
    pub(crate) fn start_async_call(
        &mut self,
        target: RuntimeFunction,
        captures: &[Value],
        context: Option<Value>,
        this_value: Value,
        new_target: Value,
        arguments: &[Value],
    ) -> Result<Value, EvalFailure> {
        let promise = self.create_promise()?;
        let record = self.create_async_activation(promise, None)?;
        let stop_depth = self.frames.len();
        let return_to = self.frames.last().map(|frame| ReturnTo {
            destination: None,
            call_pc: frame.pc,
            constructed: None,
        });
        self.push_frame(ActivationRequest {
            target,
            captures,
            context,
            this_value,
            new_target,
            arguments,
            return_to,
        })
        .map_err(|error| EvalFailure::Runtime(error.kind))?;
        self.drive_and_settle_async(record, promise, stop_depth, None)?;
        Ok(promise)
    }
}
