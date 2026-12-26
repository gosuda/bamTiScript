use super::*;

impl<'a, H: Host> Machine<'a, H> {
    pub(super) fn collect_sync_iterator_values(
        &mut self,
        iterator: Value,
    ) -> Result<Vec<Value>, EvalFailure> {
        let depth = self.native_roots.len();
        self.push_native_roots(depth, &[iterator]);
        let result: Result<Vec<Value>, EvalFailure> = (|| {
            let mut values = Vec::new();
            loop {
                self.refresh_native_roots_with(depth, |roots| {
                    roots.push(iterator);
                    roots.extend_from_slice(&values);
                });
                let (done, value) = self.iterator_next(iterator)?;
                if done {
                    return Ok(values);
                }
                values.push(value);
                self.refresh_native_roots_with(depth, |roots| {
                    roots.push(iterator);
                    roots.extend_from_slice(&values);
                });
                let bytes = values
                    .len()
                    .checked_mul(std::mem::size_of::<Value>())
                    .ok_or(EvalFailure::Runtime(
                        RuntimeErrorKind::HeapByteLimitExceeded {
                            limit: self.limits.max_heap_bytes,
                        },
                    ))?;
                self.ensure_allocation_capacity(1, bytes)
                    .map_err(EvalFailure::Runtime)?;
            }
        })();
        self.pop_native_roots(depth);
        result
    }

    // ---- operators & coercions --------------------------------------------

    pub(super) fn eval_unary(&mut self, op: UnaryOp, operand: Value) -> Result<Value, EvalFailure> {
        match op {
            UnaryOp::Void => Ok(Value::UNDEFINED),
            UnaryOp::TypeOf => {
                let text = EcmaString::encode(self.type_of(operand));
                self.allocate(HeapEntry::String(text))
                    .map_err(EvalFailure::Runtime)
            }
            UnaryOp::Plus => self.coerce_number_observable(operand),
            UnaryOp::Negate => {
                let operand = self.coerce_primitive_observable(operand, false)?;
                if let Some(value) = intrinsics::builtins::bigint::unary_minus(self, operand)? {
                    return Ok(value);
                }
                let number =
                    numeric_f64(self.to_number(operand)?).expect("ToNumber returns numeric");
                Ok(number_value(-number))
            }
            UnaryOp::BitwiseNot => {
                let operand = self.coerce_primitive_observable(operand, false)?;
                if let Some(value) = intrinsics::builtins::bigint::bitwise_not(self, operand)? {
                    return Ok(value);
                }
                Ok(Value::int32(
                    (!to_int32(numeric_f64(self.to_number(operand)?).unwrap())) as u32,
                ))
            }
            UnaryOp::LogicalNot => Ok(Value::boolean(!self.truthy(operand))),
            UnaryOp::ToString => {
                if self.string_value(operand).is_some() {
                    return Ok(operand);
                }
                let text = self.coerce_string_observable(operand)?;
                self.allocate(HeapEntry::String(text))
                    .map_err(EvalFailure::Runtime)
            }
            UnaryOp::ToPropertyKey => {
                if !self.is_object(operand) {
                    return Ok(operand);
                }
                let key = self.observable_property_key(operand)?;
                intrinsics::builtins::reflect::property_key_value(self, key)
            }
        }
    }

    pub(super) fn eval_binary(
        &mut self,
        op: BinaryOp,
        left: Value,
        right: Value,
    ) -> Result<Value, EvalFailure> {
        // Converting one operand can run user code while the other's primitive
        // is only a Rust local.
        if self.is_object(left) || self.is_object(right) {
            return self.with_temporaries(|machine| machine.binary_values(op, left, right));
        }
        self.binary_values(op, left, right)
    }

    pub(super) fn binary_values(
        &mut self,
        op: BinaryOp,
        left: Value,
        right: Value,
    ) -> Result<Value, EvalFailure> {
        match op {
            BinaryOp::StrictEqual => Ok(Value::boolean(self.strict_equal(left, right))),
            BinaryOp::StrictNotEqual => Ok(Value::boolean(!self.strict_equal(left, right))),
            BinaryOp::Equal | BinaryOp::NotEqual => {
                let equal = self.abstract_equal(left, right)?;
                Ok(Value::boolean(if op == BinaryOp::Equal {
                    equal
                } else {
                    !equal
                }))
            }
            BinaryOp::LessThan
            | BinaryOp::LessThanOrEqual
            | BinaryOp::GreaterThan
            | BinaryOp::GreaterThanOrEqual => {
                let ordering = self.relational_compare(left, right)?;
                let result = match (op, ordering) {
                    (_, None) => false,
                    (BinaryOp::LessThan, Some(order)) => order == Ordering::Less,
                    (BinaryOp::LessThanOrEqual, Some(order)) => order != Ordering::Greater,
                    (BinaryOp::GreaterThan, Some(order)) => order == Ordering::Greater,
                    (BinaryOp::GreaterThanOrEqual, Some(order)) => order != Ordering::Less,
                    _ => unreachable!(),
                };
                Ok(Value::boolean(result))
            }
            BinaryOp::InstanceOf => self.instance_of(left, right).map(Value::boolean),
            BinaryOp::In => {
                let key = self.observable_property_key(left)?;
                self.internal_has_property(right, &key).map(Value::boolean)
            }
            BinaryOp::Add => self.add(left, right),
            BinaryOp::Subtract
            | BinaryOp::Multiply
            | BinaryOp::Divide
            | BinaryOp::Remainder
            | BinaryOp::Exponent
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::UnsignedShiftRight => self.numeric_binary(op, left, right),
        }
    }

    pub(super) fn add(&mut self, left: Value, right: Value) -> Result<Value, EvalFailure> {
        let left = self.coerce_primitive_default(left)?;
        let right = self.coerce_primitive_default(right)?;
        let left_is_string = self.string_slot(left).is_some();
        let right_is_string = self.string_slot(right).is_some();
        if left_is_string || right_is_string {
            let left = self.coerce_string_value(left)?;
            let right = self.coerce_string_value(right)?;
            return self.concat_string_values(left, right);
        }
        if let Some(sum) = intrinsics::builtins::bigint::binary_op(
            self,
            intrinsics::builtins::bigint::BigIntBinaryOp::Add,
            left,
            right,
        )? {
            return Ok(sum);
        }
        let left = numeric_f64(self.to_number(left)?).unwrap();
        let right = numeric_f64(self.to_number(right)?).unwrap();
        Ok(number_value(left + right))
    }

    pub(super) fn numeric_binary(
        &mut self,
        op: BinaryOp,
        left: Value,
        right: Value,
    ) -> Result<Value, EvalFailure> {
        // ToNumeric, left first: an object operand runs its `valueOf` here, and
        // the operator only ever sees primitives after this.
        let left = self.coerce_primitive_observable(left, false)?;
        let right = self.coerce_primitive_observable(right, false)?;
        if let Some(result) =
            intrinsics::builtins::bigint::binary_op(self, bigint_binary_op(op), left, right)?
        {
            return Ok(result);
        }
        let left = numeric_f64(self.to_number(left)?).unwrap();
        let right = numeric_f64(self.to_number(right)?).unwrap();
        let value = match op {
            BinaryOp::Subtract => number_value(left - right),
            BinaryOp::Multiply => number_value(left * right),
            BinaryOp::Divide => Value::number(left / right),
            BinaryOp::Remainder => Value::number(left % right),
            BinaryOp::Exponent => Value::number(number_exponentiate(left, right)),
            BinaryOp::BitAnd => Value::int32((to_int32(left) & to_int32(right)) as u32),
            BinaryOp::BitOr => Value::int32((to_int32(left) | to_int32(right)) as u32),
            BinaryOp::BitXor => Value::int32((to_int32(left) ^ to_int32(right)) as u32),
            BinaryOp::ShiftLeft => {
                Value::int32(to_int32(left).wrapping_shl(to_uint32(right) & 31) as u32)
            }
            BinaryOp::ShiftRight => {
                Value::int32((to_int32(left) >> (to_uint32(right) & 31)) as u32)
            }
            BinaryOp::UnsignedShiftRight => {
                number_value((to_uint32(left) >> (to_uint32(right) & 31)) as f64)
            }
            _ => unreachable!("numeric binary operator partition"),
        };
        Ok(value)
    }

    pub(super) fn coercion_is_primitive(&self, value: Value) -> Result<bool, EvalFailure> {
        let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? else {
            return Ok(true);
        };
        Ok(matches!(
            self.heap[index],
            HeapEntry::String(_)
                | HeapEntry::Rope { .. }
                | HeapEntry::BigInt(_)
                | HeapEntry::Symbol { .. }
                | HeapEntry::PrivateName { .. }
        ))
    }

    pub(crate) fn coerce_primitive_default(&mut self, value: Value) -> Result<Value, EvalFailure> {
        self.coerce_primitive_with_hint(value, "default", false)
    }

    pub(crate) fn coerce_primitive_observable(
        &mut self,
        value: Value,
        prefer_string: bool,
    ) -> Result<Value, EvalFailure> {
        let hint = if prefer_string { "string" } else { "number" };
        self.coerce_primitive_with_hint(value, hint, prefer_string)
    }

    /// ToPrimitive. `hint` is what a `Symbol.toPrimitive` method receives, and
    /// `prefer_string` orders the two ordinary methods when there is none.
    pub(super) fn coerce_primitive_with_hint(
        &mut self,
        value: Value,
        hint: &str,
        prefer_string: bool,
    ) -> Result<Value, EvalFailure> {
        if self.coercion_is_primitive(value)? {
            return Ok(value);
        }
        let key = self.property_key_from_value(self.intrinsics.builtins.symbol_to_primitive())?;
        let exotic = self.get_property_key(value, &key)?;
        if !matches!(exotic.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            if !self.is_callable(exotic)? {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Symbol.toPrimitive is not a function",
                }));
            }
            let hint = self
                .allocate(HeapEntry::String(EcmaString::encode(hint)))
                .map_err(EvalFailure::Runtime)?;
            let primitive = self.call_value(exotic, value, &[hint])?;
            if self.coercion_is_primitive(primitive)? {
                return Ok(primitive);
            }
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Symbol.toPrimitive returned an object",
            }));
        }
        self.ordinary_to_primitive(value, prefer_string)
    }

    /// `OrdinaryToPrimitive`: the two ordinary methods, in hint order.
    pub(crate) fn ordinary_to_primitive(
        &mut self,
        value: Value,
        prefer_string: bool,
    ) -> Result<Value, EvalFailure> {
        let methods = if prefer_string {
            ["toString", "valueOf"]
        } else {
            ["valueOf", "toString"]
        };
        for name in methods {
            let method = self.get_named_property(value, name)?;
            if !self.is_callable(method)? {
                continue;
            }
            let primitive = self.call_value(method, value, &[])?;
            if self.coercion_is_primitive(primitive)? {
                return Ok(primitive);
            }
        }
        Err(EvalFailure::Throw(ThrowOrigin::TypeError {
            operation: "cannot convert object to primitive",
        }))
    }

    pub(crate) fn coerce_string_observable(
        &mut self,
        value: Value,
    ) -> Result<EcmaString, EvalFailure> {
        let primitive = self.coerce_primitive_observable(value, true)?;
        self.to_string(primitive)
    }

    /// Coerces a primitive to a string value, keeping an existing string or
    /// rope instead of reallocating its text.
    pub(crate) fn coerce_string_value(&mut self, value: Value) -> Result<Value, EvalFailure> {
        if self.string_slot(value).is_some() {
            return Ok(value);
        }
        let text = self.to_string(value)?;
        self.allocate(HeapEntry::String(text))
            .map_err(EvalFailure::Runtime)
    }

    /// Concatenates two string values. An empty operand yields the other
    /// value, and a result of `ROPE_MIN_UNITS` or more keeps its halves.
    pub(crate) fn concat_string_values(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Value, EvalFailure> {
        let left_len =
            u32::try_from(self.string_len(self.string_slot(left).expect("left is a string")))
                .expect("a string length fits in u32");
        let right_len =
            u32::try_from(self.string_len(self.string_slot(right).expect("right is a string")))
                .expect("a string length fits in u32");
        if left_len == 0 {
            return Ok(right);
        }
        if right_len == 0 {
            return Ok(left);
        }
        let len = left_len.checked_add(right_len).ok_or(EvalFailure::Runtime(
            RuntimeErrorKind::HeapByteLimitExceeded {
                limit: self.limits.max_heap_bytes,
            },
        ))?;
        if len >= ROPE_MIN_UNITS {
            self.ensure_allocation_capacity(1, (len as usize).saturating_mul(2))
                .map_err(EvalFailure::Runtime)?;
            return self
                .allocate(HeapEntry::Rope { left, right, len })
                .map_err(EvalFailure::Runtime);
        }
        let left_slot = self.string_slot(left).expect("left is a string");
        let right_slot = self.string_slot(right).expect("right is a string");
        let left_text = self.flat_string(left_slot);
        let right_text = self.flat_string(right_slot);
        let mut builder = EcmaStringBuilder::with_capacity(len as usize);
        for &unit in left_text.as_units() {
            builder.push_unit(unit);
        }
        for &unit in right_text.as_units() {
            builder.push_unit(unit);
        }
        self.allocate(HeapEntry::String(builder.finish()))
            .map_err(EvalFailure::Runtime)
    }

    pub(crate) fn coerce_number_observable(&mut self, value: Value) -> Result<Value, EvalFailure> {
        let primitive = self.coerce_primitive_observable(value, false)?;
        self.to_number(primitive)
    }

    #[expect(
        clippy::wrong_self_convention,
        reason = "ToNumber flattens rope operands, which needs the machine mutably"
    )]
    pub(super) fn to_number(&mut self, value: Value) -> Result<Value, EvalFailure> {
        if let Some(index) = self.string_slot(value) {
            let text = self.flat_string(index);
            return Ok(number_value(parse_number(&text)));
        }
        if let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
            let elements = match &self.heap[index] {
                HeapEntry::Array { elements, .. } => Some(elements.clone()),
                _ => None,
            };
            if let Some(elements) = elements {
                return match elements.len() {
                    0 => Ok(Value::int32(0)),
                    1 => self.to_number(elements[0]),
                    _ => Ok(Value::number(f64::NAN)),
                };
            }
        }
        match value.decode() {
            Some(Decoded::Number(_)) | Some(Decoded::Int32(_)) => self.to_primitive(value),
            Some(Decoded::Undefined) => Ok(Value::number(f64::NAN)),
            Some(Decoded::Null) => Ok(Value::int32(0)),
            Some(Decoded::Boolean(value)) => Ok(Value::int32(u32::from(value))),
            Some(Decoded::Hole) | Some(Decoded::Uninitialized) => Ok(Value::number(f64::NAN)),
            Some(Decoded::HeapRef(_)) => {
                match self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
                    Some(index) => match &self.heap[index] {
                        HeapEntry::String(_) | HeapEntry::Rope { .. } => {
                            unreachable!("string values coerce before the heap match")
                        }
                        HeapEntry::Array { .. } => {
                            unreachable!("array values coerce before the heap match")
                        }
                        HeapEntry::BigInt(_) => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                            operation: "convert bigint to number",
                        })),
                        HeapEntry::Proxy { .. } | HeapEntry::ProxyRevoker { .. } => {
                            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "convert proxy to number",
                            }))
                        }
                        HeapEntry::Symbol { .. } | HeapEntry::PrivateName { .. } => {
                            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "convert symbol to number",
                            }))
                        }
                        HeapEntry::Object { .. }
                        | HeapEntry::Generator { .. }
                        | HeapEntry::AsyncGenerator { .. }
                        | HeapEntry::AsyncFromSync { .. }
                        | HeapEntry::Script { .. }
                        | HeapEntry::Function { .. }
                        | HeapEntry::ModuleNamespace { .. }
                        | HeapEntry::ExternalModuleNamespace { .. }
                        | HeapEntry::HashState { .. }
                        | HeapEntry::NativeFunction { .. }
                        | HeapEntry::RegExp { .. }
                        | HeapEntry::Date { .. }
                        | HeapEntry::Temporal { .. }
                        | HeapEntry::Intl { .. }
                        | HeapEntry::BuiltinIterator { .. }
                        | HeapEntry::Collection { .. }
                        | HeapEntry::TypedArray { .. }
                        | HeapEntry::ArrayBuffer { .. }
                        | HeapEntry::SharedArrayBuffer { .. }
                        | HeapEntry::DataView { .. }
                        | HeapEntry::Promise { .. }
                        | HeapEntry::DisposableStack { .. }
                        | HeapEntry::PromiseResolver { .. }
                        | HeapEntry::PromiseAll { .. }
                        | HeapEntry::AsyncActivation { .. }
                        | HeapEntry::PromiseAllElement { .. }
                        | HeapEntry::ProcessEnv { .. }
                        | HeapEntry::Iterator { .. }
                        | HeapEntry::Timeout { .. }
                        | HeapEntry::WeakRef { .. }
                        | HeapEntry::FinalizationRegistry { .. } => Ok(Value::number(f64::NAN)),
                        HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
                    },
                    None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "coerce host object to number",
                    })),
                }
            }
            None => Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value,
            })),
        }
    }

    pub(super) fn truthy(&self, value: Value) -> bool {
        match value.decode() {
            Some(Decoded::Number(number)) => number != 0.0 && !number.is_nan(),
            Some(Decoded::Int32(value)) => value != 0,
            Some(Decoded::Undefined | Decoded::Null | Decoded::Hole | Decoded::Uninitialized)
            | None => false,
            Some(Decoded::Boolean(value)) => value,
            Some(Decoded::HeapRef(_)) => match self.runtime_slot(value) {
                Ok(Some(index)) => match &self.heap[index] {
                    HeapEntry::String(text) => !text.is_empty(),
                    HeapEntry::Rope { len, .. } => *len != 0,
                    HeapEntry::BigInt(text) => text != "0",
                    HeapEntry::Object { .. }
                    | HeapEntry::Generator { .. }
                    | HeapEntry::AsyncGenerator { .. }
                    | HeapEntry::AsyncFromSync { .. }
                    | HeapEntry::Script { .. }
                    | HeapEntry::Array { .. }
                    | HeapEntry::Function { .. }
                    | HeapEntry::ModuleNamespace { .. }
                    | HeapEntry::ExternalModuleNamespace { .. }
                    | HeapEntry::HashState { .. }
                    | HeapEntry::NativeFunction { .. }
                    | HeapEntry::Symbol { .. }
                    | HeapEntry::PrivateName { .. }
                    | HeapEntry::RegExp { .. }
                    | HeapEntry::Date { .. }
                    | HeapEntry::Temporal { .. }
                    | HeapEntry::Intl { .. }
                    | HeapEntry::BuiltinIterator { .. }
                    | HeapEntry::Collection { .. }
                    | HeapEntry::TypedArray { .. }
                    | HeapEntry::ArrayBuffer { .. }
                    | HeapEntry::SharedArrayBuffer { .. }
                    | HeapEntry::DataView { .. }
                    | HeapEntry::Promise { .. }
                    | HeapEntry::DisposableStack { .. }
                    | HeapEntry::PromiseResolver { .. }
                    | HeapEntry::PromiseAll { .. }
                    | HeapEntry::AsyncActivation { .. }
                    | HeapEntry::PromiseAllElement { .. }
                    | HeapEntry::ProcessEnv { .. }
                    | HeapEntry::Iterator { .. }
                    | HeapEntry::Timeout { .. }
                    | HeapEntry::WeakRef { .. }
                    | HeapEntry::FinalizationRegistry { .. }
                    | HeapEntry::Proxy { .. }
                    | HeapEntry::ProxyRevoker { .. } => true,
                    HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
                },
                Ok(None) => true,
                Err(_) => false,
            },
        }
    }

    pub(super) fn type_of(&self, value: Value) -> &'static str {
        match value.decode() {
            Some(Decoded::Undefined | Decoded::Hole | Decoded::Uninitialized) | None => "undefined",
            Some(Decoded::Number(_) | Decoded::Int32(_)) => "number",
            Some(Decoded::Null) => "object",
            Some(Decoded::Boolean(_)) => "boolean",
            Some(Decoded::HeapRef(_)) => match self.runtime_slot(value) {
                Ok(Some(index)) => match &self.heap[index] {
                    HeapEntry::String(_) | HeapEntry::Rope { .. } => "string",
                    HeapEntry::BigInt(_) => "bigint",
                    HeapEntry::Function { .. } | HeapEntry::NativeFunction { .. } => "function",
                    HeapEntry::Symbol { .. } => "symbol",
                    HeapEntry::PrivateName { .. } => "object",
                    HeapEntry::Proxy { .. } => {
                        if self.is_callable(value).unwrap_or(false) {
                            "function"
                        } else {
                            "object"
                        }
                    }
                    HeapEntry::ProxyRevoker { .. } => "function",
                    HeapEntry::Object { .. }
                    | HeapEntry::Generator { .. }
                    | HeapEntry::AsyncGenerator { .. }
                    | HeapEntry::AsyncFromSync { .. }
                    | HeapEntry::Script { .. }
                    | HeapEntry::Array { .. }
                    | HeapEntry::ModuleNamespace { .. }
                    | HeapEntry::ExternalModuleNamespace { .. }
                    | HeapEntry::HashState { .. }
                    | HeapEntry::RegExp { .. }
                    | HeapEntry::Date { .. }
                    | HeapEntry::Temporal { .. }
                    | HeapEntry::Intl { .. }
                    | HeapEntry::BuiltinIterator { .. }
                    | HeapEntry::Collection { .. }
                    | HeapEntry::TypedArray { .. }
                    | HeapEntry::ArrayBuffer { .. }
                    | HeapEntry::SharedArrayBuffer { .. }
                    | HeapEntry::DataView { .. }
                    | HeapEntry::Promise { .. }
                    | HeapEntry::DisposableStack { .. }
                    | HeapEntry::PromiseResolver { .. }
                    | HeapEntry::PromiseAll { .. }
                    | HeapEntry::AsyncActivation { .. }
                    | HeapEntry::PromiseAllElement { .. }
                    | HeapEntry::ProcessEnv { .. }
                    | HeapEntry::Iterator { .. }
                    | HeapEntry::Timeout { .. }
                    | HeapEntry::WeakRef { .. }
                    | HeapEntry::FinalizationRegistry { .. } => "object",
                    HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
                },
                _ => "object",
            },
        }
    }

    pub(super) fn strict_equal(&mut self, left: Value, right: Value) -> bool {
        match (left.decode(), right.decode()) {
            (Some(Decoded::Number(a)), Some(Decoded::Number(b))) => a == b,
            (Some(Decoded::Number(a)), Some(Decoded::Int32(b)))
            | (Some(Decoded::Int32(b)), Some(Decoded::Number(a))) => a == f64::from(b as i32),
            (Some(Decoded::Int32(a)), Some(Decoded::Int32(b))) => a == b,
            (Some(Decoded::HeapRef(_)), Some(Decoded::HeapRef(_))) => {
                let (left_slot, right_slot) =
                    match (self.runtime_slot(left), self.runtime_slot(right)) {
                        (Ok(Some(a)), Ok(Some(b))) => (a, b),
                        _ => return left == right,
                    };
                if let (Some(a), Some(b)) = (self.string_slot(left), self.string_slot(right)) {
                    return self.flat_string(a) == self.flat_string(b);
                }
                match (&self.heap[left_slot], &self.heap[right_slot]) {
                    (HeapEntry::BigInt(a), HeapEntry::BigInt(b)) => a == b,
                    _ => left == right,
                }
            }
            _ => left == right,
        }
    }

    pub(super) fn ecma_type_tag(&self, value: Value) -> u8 {
        match value.decode() {
            Some(Decoded::Undefined | Decoded::Hole | Decoded::Uninitialized) | None => 0,
            Some(Decoded::Null) => 1,
            Some(Decoded::Boolean(_)) => 2,
            Some(Decoded::Int32(_) | Decoded::Number(_)) => 3,
            Some(Decoded::HeapRef(_)) => {
                if self.string_slot(value).is_some() {
                    4
                } else if let Ok(Some(slot)) = self.runtime_slot(value) {
                    match &self.heap[slot] {
                        HeapEntry::Symbol { .. } => 5,
                        HeapEntry::BigInt(_) => 6,
                        _ => 7,
                    }
                } else {
                    7
                }
            }
        }
    }

    pub(super) fn abstract_equal(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<bool, EvalFailure> {
        if self.ecma_type_tag(left) == self.ecma_type_tag(right) {
            return Ok(self.strict_equal(left, right));
        }
        let left_nullish = matches!(
            left.decode(),
            Some(Decoded::Null | Decoded::Undefined | Decoded::Hole | Decoded::Uninitialized)
                | None
        );
        let right_nullish = matches!(
            right.decode(),
            Some(Decoded::Null | Decoded::Undefined | Decoded::Hole | Decoded::Uninitialized)
                | None
        );
        if left_nullish || right_nullish {
            return Ok(left_nullish && right_nullish);
        }
        let left_object = self.is_object(left);
        let right_object = self.is_object(right);
        if left_object && !right_object {
            let primitive = self.coerce_primitive_default(left)?;
            return self.abstract_equal(primitive, right);
        }
        if !left_object && right_object {
            let primitive = self.coerce_primitive_default(right)?;
            return self.abstract_equal(left, primitive);
        }
        if let Some(equal) = intrinsics::builtins::bigint::loose_equals(self, left, right)? {
            return Ok(equal);
        }
        let left_number = self.to_number(left);
        let right_number = self.to_number(right);
        match (left_number, right_number) {
            (Ok(left), Ok(right)) => Ok(numeric_f64(left).unwrap() == numeric_f64(right).unwrap()),
            _ => Ok(false),
        }
    }

    pub(super) fn relational_compare(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Option<Ordering>, EvalFailure> {
        let left = self.coerce_primitive_observable(left, false)?;
        let right = self.coerce_primitive_observable(right, false)?;
        if let (Some(left), Some(right)) = (self.string_text(left), self.string_text(right)) {
            return Ok(Some(left.cmp(&right)));
        }
        if let Some(ordering) = intrinsics::builtins::bigint::compare(self, left, right)? {
            return Ok(ordering);
        }
        let left = numeric_f64(self.to_number(left)?).unwrap();
        let right = numeric_f64(self.to_number(right)?).unwrap();
        Ok(left.partial_cmp(&right))
    }

    /// `value instanceof constructor` per ECMA-262 §13.10.3 InstanceofOperator.
    ///
    /// The right-hand side is first consulted for a callable
    /// `Symbol.hasInstance`; when present and callable it is called with
    /// `value` and its result coerced to boolean. Only when `@@hasInstance`
    /// is absent (or nullish) does the operator fall back to the ordinary
    /// prototype-chain check. A present-but-non-callable handler is a
    /// TypeError, matching `GetMethod`.
    pub(super) fn instance_of(
        &mut self,
        value: Value,
        constructor: Value,
    ) -> Result<bool, EvalFailure> {
        if !self.is_object(constructor) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "instanceof",
            }));
        }
        let key = self.has_instance_key()?;
        let handler = self.get_property_key(constructor, &key)?;
        if matches!(handler.decode(), Some(Decoded::Undefined | Decoded::Null)) {
            if !self.is_callable(constructor)? {
                return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "instanceof",
                }));
            }
            return self.ordinary_has_instance(value, constructor);
        }
        // GetMethod: a present, non-nullish handler must be callable.
        if !self.is_callable(handler)? {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "instanceof Symbol.hasInstance is not callable",
            }));
        }
        let result = self.call_value(handler, constructor, &[value])?;
        Ok(self.to_boolean(result))
    }

    /// `OrdinaryHasInstance` (ECMA-262 §7.3.20): walks `value`'s prototype
    /// chain for the constructor's own `prototype` object, matching by heap
    /// identity. A bound function defers to `instanceof` on its target, and a
    /// non-callable receiver is simply not a constructor of anything.
    pub(super) fn ordinary_has_instance(
        &mut self,
        value: Value,
        constructor: Value,
    ) -> Result<bool, EvalFailure> {
        if !self.is_callable(constructor)? {
            return Ok(false);
        }
        if let Some(index) = self
            .runtime_slot(constructor)
            .map_err(EvalFailure::Runtime)?
            && let HeapEntry::NativeFunction {
                callable: NativeCallable::Bound(bound),
                ..
            } = &self.heap[index]
        {
            let target = bound.target;
            return self.instance_of(value, target);
        }
        if !self.is_object(value) {
            return Ok(false);
        }
        let prototype_key = PropertyKey::Named(self.intern_str("prototype"));
        let prototype = self.internal_get(constructor, &prototype_key, constructor)?;
        if !self.is_object(prototype) {
            return Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "instanceof prototype is not an object",
            }));
        }
        let target_slot = self.runtime_slot(prototype).map_err(EvalFailure::Runtime)?;
        let mut node = match self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
            Some(node) => node,
            None => return Ok(false),
        };
        let mut guard = 0;
        loop {
            match self.internal_get_prototype_of(self.value_for_runtime_index(node)?)? {
                Some(next) => {
                    node = self
                        .runtime_slot(next)
                        .map_err(EvalFailure::Runtime)?
                        .ok_or(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                            value: next,
                        }))?;
                    if Some(node) == target_slot {
                        return Ok(true);
                    }
                    guard += 1;
                    if guard > self.heap.len() + 1 {
                        return Ok(false);
                    }
                }
                None => return Ok(false),
            }
        }
    }

    /// Resolves and caches the `PropertyKey` for the well-known
    /// `Symbol.hasInstance` symbol. The symbol is a read-only,
    /// non-configurable property of the `Symbol` constructor installed once
    /// during intrinsic initialization, so its heap index is stable for the
    /// machine's lifetime; caching it keeps the per-`instanceof` cost to the
    /// single property lookup the spec requires rather than re-deriving the
    /// symbol key on every call.
    pub(super) fn has_instance_key(&mut self) -> Result<PropertyKey, EvalFailure> {
        if let Some(index) = self.has_instance_symbol {
            return Ok(PropertyKey::Symbol(index));
        }
        let symbol_constructor = self
            .intrinsics
            .global("Symbol")
            .expect("Symbol intrinsics install before instanceof");
        let index = self
            .runtime_slot(symbol_constructor)
            .map_err(EvalFailure::Runtime)?
            .expect("Symbol constructor is an engine object");
        let has_instance = self.intern_str("hasInstance");
        let symbol = match self.own_get_atom(index, has_instance) {
            Some(Found::Value(value)) => value,
            _ => unreachable!("Symbol.hasInstance is a readonly data property"),
        };
        let symbol_index = self
            .runtime_slot(symbol)
            .map_err(EvalFailure::Runtime)?
            .expect("Symbol.hasInstance is an engine symbol") as u32;
        self.has_instance_symbol = Some(symbol_index);
        Ok(PropertyKey::Symbol(symbol_index))
    }

    pub(super) fn value_to_string(
        &mut self,
        value: Value,
        depth: usize,
    ) -> Result<EcmaString, EvalFailure> {
        if depth >= 32 {
            return Ok(EcmaString::default());
        }
        if let Some(index) = self.string_slot(value) {
            return Ok(self.flat_string(index));
        }
        if let Some(index) = self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
            let elements = match &self.heap[index] {
                HeapEntry::Array { elements, .. } => Some(elements.clone()),
                _ => None,
            };
            if let Some(elements) = elements {
                let mut text = EcmaStringBuilder::new();
                for (position, element) in elements.iter().copied().enumerate() {
                    if position != 0 {
                        text.push_unit(u16::from(b','));
                    }
                    if element != Value::HOLE
                        && element != Value::NULL
                        && element != Value::UNDEFINED
                    {
                        for &unit in self.value_to_string(element, depth + 1)?.as_units() {
                            text.push_unit(unit);
                        }
                    }
                }
                return Ok(text.finish());
            }
        }
        let ascii = |text: String| EcmaString::encode(&text);
        match value.decode() {
            Some(Decoded::Number(number)) => Ok(ascii(Self::ordinary_number_to_string(number))),
            Some(Decoded::Int32(raw)) => Ok(ascii((raw as i32).to_string())),
            Some(Decoded::Undefined | Decoded::Uninitialized) => {
                Ok(EcmaString::encode("undefined"))
            }
            Some(Decoded::Null) => Ok(EcmaString::encode("null")),
            Some(Decoded::Boolean(value)) => {
                Ok(EcmaString::encode(if value { "true" } else { "false" }))
            }
            Some(Decoded::Hole) => Ok(EcmaString::default()),
            Some(Decoded::HeapRef(_)) => {
                match self.runtime_slot(value).map_err(EvalFailure::Runtime)? {
                    Some(index) => match &self.heap[index] {
                        HeapEntry::String(_) | HeapEntry::Rope { .. } => {
                            unreachable!("string values convert before the heap match")
                        }
                        HeapEntry::BigInt(text) => Ok(EcmaString::encode(text)),
                        HeapEntry::Proxy { .. } => Ok(EcmaString::encode("[object Object]")),
                        HeapEntry::ProxyRevoker { .. } => {
                            Ok(EcmaString::encode("function () { [native code] }"))
                        }
                        HeapEntry::Object { .. }
                        | HeapEntry::Generator { .. }
                        | HeapEntry::AsyncGenerator { .. }
                        | HeapEntry::AsyncFromSync { .. }
                        | HeapEntry::Script { .. }
                        | HeapEntry::Date { .. }
                        | HeapEntry::Temporal { .. }
                        | HeapEntry::Intl { .. }
                        | HeapEntry::BuiltinIterator { .. }
                        | HeapEntry::Collection { .. }
                        | HeapEntry::TypedArray { .. }
                        | HeapEntry::ArrayBuffer { .. }
                        | HeapEntry::SharedArrayBuffer { .. }
                        | HeapEntry::DataView { .. }
                        | HeapEntry::Promise { .. }
                        | HeapEntry::DisposableStack { .. }
                        | HeapEntry::PromiseResolver { .. }
                        | HeapEntry::PromiseAll { .. }
                        | HeapEntry::AsyncActivation { .. }
                        | HeapEntry::PromiseAllElement { .. }
                        | HeapEntry::ModuleNamespace { .. }
                        | HeapEntry::ExternalModuleNamespace { .. }
                        | HeapEntry::ProcessEnv { .. }
                        | HeapEntry::Iterator { .. }
                        | HeapEntry::Timeout { .. }
                        | HeapEntry::HashState { .. }
                        | HeapEntry::WeakRef { .. }
                        | HeapEntry::FinalizationRegistry { .. } => {
                            Ok(EcmaString::encode("[object Object]"))
                        }
                        HeapEntry::RegExp { pattern, flags, .. } => {
                            let mut builder = EcmaStringBuilder::with_capacity(
                                pattern
                                    .len_units()
                                    .saturating_add(flags.len_units())
                                    .saturating_add(2),
                            );
                            builder.push_unit(u16::from(b'/'));
                            for &unit in pattern.as_units() {
                                builder.push_unit(unit);
                            }
                            builder.push_unit(u16::from(b'/'));
                            for &unit in flags.as_units() {
                                builder.push_unit(unit);
                            }
                            Ok(builder.finish())
                        }
                        HeapEntry::Symbol { .. } => {
                            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "convert symbol to string",
                            }))
                        }
                        HeapEntry::PrivateName { .. } => {
                            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                                operation: "convert private name to string",
                            }))
                        }
                        HeapEntry::Function {
                            module, function, ..
                        } => {
                            let flags = self.module_code(*module).functions()
                                [function.get() as usize]
                                .flags();
                            Ok(EcmaString::encode(
                                match (flags.is_async, flags.is_generator) {
                                    (true, true) => "async function* () { [bytecode] }",
                                    (true, false) => "async function () { [bytecode] }",
                                    (false, true) => "function* () { [bytecode] }",
                                    (false, false) => "function () { [bytecode] }",
                                },
                            ))
                        }
                        HeapEntry::NativeFunction { .. } => {
                            Ok(EcmaString::encode("function () { [native code] }"))
                        }
                        HeapEntry::Array { .. } => {
                            unreachable!("array values convert before the heap match")
                        }
                        HeapEntry::Vacant => unreachable!("runtime_slot rejects vacant slots"),
                    },
                    None => Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                        operation: "coerce host object to string",
                    })),
                }
            }
            None => Err(EvalFailure::Runtime(RuntimeErrorKind::InvalidValue {
                value,
            })),
        }
    }

    pub(super) fn string_text(&mut self, value: Value) -> Option<EcmaString> {
        let index = self.string_slot(value)?;
        Some(self.flat_string(index))
    }
}
