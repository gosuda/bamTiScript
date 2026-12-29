use super::*;

// -- Speculative fast paths (optimized tier only) ----------------------------

#[cfg(feature = "host-jit")]
impl<'a> Lowering<'a> {
    /// The profile of `pc` when this compile is optimized and the site saw at
    /// least one operand.
    fn speculation_profile(&self, pc: usize) -> Option<bamts_native::tiering::SiteProfile> {
        let speculation = self.speculation?;
        let profile = speculation.profile.get(pc).copied()?;
        (profile.bits() != 0).then_some(profile)
    }

    /// True when `pc` lowers to a guarded fast path, which moves the fuel
    /// prologue after the guards so a failed guard charges nothing.
    pub(super) fn speculates_at(&self, pc: usize, instruction: Instruction) -> bool {
        let Some(profile) = self.speculation_profile(pc) else {
            return false;
        };
        if self.speculation.is_some_and(|s| s.force_guard_failure) {
            return true;
        }
        match instruction {
            Instruction::Binary { op, .. } => speculative_plan(op, profile).is_some(),
            Instruction::GetProperty { .. } | Instruction::SetProperty { .. } => {
                profile.is_numeric()
            }
            _ => false,
        }
    }

    /// The shared speculation-exit block, created on first use. Its body is
    /// written once, after every instruction, by
    /// [`Lowering::emit_speculation_exit_body`].
    fn speculation_exit(&mut self) -> Block {
        *self
            .speculation_exit
            .get_or_insert_with(|| self.builder.create_block())
    }

    /// Writes the boxed `TRAP_SPECULATION` word to `out.value` and returns
    /// `FatalTrap`, when any guard branched to the exit block.
    pub(super) fn emit_speculation_exit_body(&mut self) {
        let Some(block) = self.speculation_exit else {
            return;
        };
        self.builder.switch_to_block(block);
        let value = self.builder.ins().iconst(types::I64, SPECULATION_TRAP_BITS);
        self.store_completion_value(value);
        let tag = self.iconst32(TAG_FATAL_TRAP);
        self.builder.ins().return_(&[tag]);
    }

    /// Continues only when `ok` holds; otherwise jumps to the shared exit.
    ///
    /// Every guard of an instruction is emitted before its value is computed
    /// and before `dst` is stored, so a failing guard leaves no observable
    /// effect: the faulting `bytecode_pc`, the untouched register file, and no
    /// helper call.
    fn speculation_guard(&mut self, ok: Value) {
        let ok = match self.speculation {
            Some(speculation) if speculation.force_guard_failure => self.iconst32(0),
            _ => ok,
        };
        let exit = self.speculation_exit();
        let proceed = self.builder.create_block();
        self.builder.ins().brif(ok, proceed, &[], exit, &[]);
        self.builder.switch_to_block(proceed);
    }

    /// `(word >> 32) == 0x7ffa_0000`: a well-formed boxed `int32`.
    fn is_int32_word(&mut self, word: Value) -> Value {
        let high = self.builder.ins().ushr_imm_u(word, 32);
        self.builder
            .ins()
            .icmp_imm_u(IntCC::Equal, high, INT32_HIGH_WORD)
    }

    /// `!is_boxed(word)`: a non-boxed arithmetic double (including `NaN`).
    fn is_number_word(&mut self, word: Value) -> Value {
        let header = self.builder.ins().band_imm_s(word, BOXED_HEADER_MASK);
        let header_is_nan = self
            .builder
            .ins()
            .icmp_imm_u(IntCC::Equal, header, CANONICAL_NAN_BITS);
        let tag = self.builder.ins().band_imm_s(word, BOXED_TAG_MASK);
        let tag_nonzero = self.builder.ins().icmp_imm_u(IntCC::NotEqual, tag, 0);
        let boxed = self.builder.ins().band(header_is_nan, tag_nonzero);
        self.builder.ins().icmp_imm_u(IntCC::Equal, boxed, 0)
    }

    /// A boxed `int32` or a non-boxed number: the set `number_operand`
    /// converts. Guarding on `is_number_word` alone would reject every boxed
    /// `int32` and deopt a genuine numeric site forever.
    fn is_numeric_word(&mut self, word: Value) -> Value {
        let int32 = self.is_int32_word(word);
        let double = self.is_number_word(word);
        self.builder.ins().bor(int32, double)
    }

    /// The f64 the interpreter's `numeric_f64` would read from `word`, which
    /// must already have passed [`Lowering::is_number_word`] or
    /// [`Lowering::is_int32_word`].
    fn number_operand(&mut self, word: Value) -> Value {
        let is_int32 = self.is_int32_word(word);
        let low = self.builder.ins().ireduce(types::I32, word);
        let wide = self.builder.ins().sextend(types::I64, low);
        let from_int32 = self.builder.ins().fcvt_from_sint(types::F64, wide);
        let from_bits = self.builder.ins().bitcast(types::F64, BITCAST_FLAGS, word);
        self.builder.ins().select(is_int32, from_int32, from_bits)
    }

    /// `Value::int32(raw)`: `0x7ffa_0000_0000_0000 | zext(raw)`.
    fn tagged_int32(&mut self, raw: Value) -> Value {
        let wide = self.builder.ins().uextend(types::I64, raw);
        self.builder.ins().bor_imm_u(wide, INT32_WORD_PREFIX)
    }

    /// `Value::number(number)`: canonical NaN, else the raw IEEE bits.
    fn double_word(&mut self, number: Value) -> Value {
        let bits = self
            .builder
            .ins()
            .bitcast(types::I64, BITCAST_FLAGS, number);
        let is_nan = self.builder.ins().fcmp(FloatCC::Unordered, number, number);
        let canonical = self.builder.ins().iconst(types::I64, CANONICAL_NAN_BITS);
        self.builder.ins().select(is_nan, canonical, bits)
    }

    /// The word `number_value(number)` produces: a boxed `int32` for a finite
    /// integral value inside the `i32` range that is not negative zero, else a
    /// double. `-0.0` must stay a double because `1 / -0` distinguishes it.
    fn compacted_number_word(&mut self, number: Value) -> Value {
        let zero = self.builder.ins().f64const(0.0);
        let lower_bound = self.builder.ins().f64const(INT32_MIN_AS_F64);
        let upper_bound = self.builder.ins().f64const(INT32_MAX_AS_F64);
        let at_least_min =
            self.builder
                .ins()
                .fcmp(FloatCC::GreaterThanOrEqual, number, lower_bound);
        let at_most_max = self
            .builder
            .ins()
            .fcmp(FloatCC::LessThanOrEqual, number, upper_bound);
        let in_range = self.builder.ins().band(at_least_min, at_most_max);
        let truncated = self.builder.ins().trunc(number);
        let integral = self.builder.ins().fcmp(FloatCC::Equal, truncated, number);
        let is_zero = self.builder.ins().fcmp(FloatCC::Equal, number, zero);
        let bits = self
            .builder
            .ins()
            .bitcast(types::I64, BITCAST_FLAGS, number);
        let negative = self
            .builder
            .ins()
            .icmp_imm_s(IntCC::SignedLessThan, bits, 0);
        let negative_zero = self.builder.ins().band(is_zero, negative);
        let not_negative_zero = self
            .builder
            .ins()
            .icmp_imm_u(IntCC::Equal, negative_zero, 0);
        let compact = self.builder.ins().band(in_range, integral);
        let compact = self.builder.ins().band(compact, not_negative_zero);
        let raw = self.builder.ins().fcvt_to_sint_sat(types::I32, number);
        let boxed = self.tagged_int32(raw);
        let double = self.double_word(number);
        self.builder.ins().select(compact, boxed, double)
    }

    /// `Value::boolean(condition)`.
    fn boolean_word(&mut self, condition: Value) -> Value {
        let raw = self.builder.ins().uextend(types::I64, condition);
        self.builder.ins().bor_imm_u(raw, FALSE_BITS)
    }

    /// Emits the optimized form of a `Binary` site, or returns `false` when the
    /// profile and operator select no fast path (the helper call then runs).
    pub(super) fn emit_speculated_binary(
        &mut self,
        pc: usize,
        dst: Register,
        op: BinaryOp,
        left: Register,
        right: Register,
    ) -> bool {
        let Some(profile) = self.speculation_profile(pc) else {
            return false;
        };
        let Some(plan) = speculative_plan(op, profile) else {
            return false;
        };
        let handles = self.load_handles();
        let left_word = self.load_register(handles, left);
        let right_word = self.load_register(handles, right);
        match plan {
            SpeculativePlan::Int32 => {
                let ok_left = self.is_int32_word(left_word);
                let ok_right = self.is_int32_word(right_word);
                let ok = self.builder.ins().band(ok_left, ok_right);
                self.speculation_guard(ok);
                self.emit_consume_fuel();
                let handles = self.load_handles();
                let left_raw = self.builder.ins().ireduce(types::I32, left_word);
                let right_raw = self.builder.ins().ireduce(types::I32, right_word);
                let result = self.emit_int32_binary(op, left_raw, right_raw);
                self.store_register(handles, dst, result);
            }
            SpeculativePlan::Double => {
                let ok_left = self.is_numeric_word(left_word);
                let ok_right = self.is_numeric_word(right_word);
                let ok = self.builder.ins().band(ok_left, ok_right);
                self.speculation_guard(ok);
                self.emit_consume_fuel();
                let handles = self.load_handles();
                let left_number = self.number_operand(left_word);
                let right_number = self.number_operand(right_word);
                let result = self.emit_double_binary(op, left_number, right_number);
                self.store_register(handles, dst, result);
            }
        }
        self.jump_to_next(pc);
        true
    }

    /// The inline `int32` operation. Add, subtract, and multiply widen to 64
    /// bits so an `i32` overflow is visible, then compact exactly like
    /// `number_value`; bitwise operators reproduce `to_int32`/`to_uint32`.
    fn emit_int32_binary(&mut self, op: BinaryOp, left: Value, right: Value) -> Value {
        match op {
            BinaryOp::Add | BinaryOp::Subtract | BinaryOp::Multiply => {
                let left_wide = self.builder.ins().sextend(types::I64, left);
                let right_wide = self.builder.ins().sextend(types::I64, right);
                let wide = match op {
                    BinaryOp::Add => self.builder.ins().iadd(left_wide, right_wide),
                    BinaryOp::Subtract => self.builder.ins().isub(left_wide, right_wide),
                    _ => self.builder.ins().imul(left_wide, right_wide),
                };
                let low = self.builder.ins().ireduce(types::I32, wide);
                let narrow = self.builder.ins().sextend(types::I64, low);
                let fits = self.builder.ins().icmp(IntCC::Equal, narrow, wide);
                let boxed = self.tagged_int32(low);
                let number = self.builder.ins().fcvt_from_sint(types::F64, wide);
                let double = self.double_word(number);
                self.builder.ins().select(fits, boxed, double)
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                let raw = match op {
                    BinaryOp::BitAnd => self.builder.ins().band(left, right),
                    BinaryOp::BitOr => self.builder.ins().bor(left, right),
                    _ => self.builder.ins().bxor(left, right),
                };
                self.tagged_int32(raw)
            }
            BinaryOp::ShiftLeft | BinaryOp::ShiftRight => {
                let amount = self.builder.ins().band_imm_u(right, 31);
                let raw = match op {
                    BinaryOp::ShiftLeft => self.builder.ins().ishl(left, amount),
                    _ => self.builder.ins().sshr(left, amount),
                };
                self.tagged_int32(raw)
            }
            BinaryOp::UnsignedShiftRight => {
                let amount = self.builder.ins().band_imm_u(right, 31);
                let shifted = self.builder.ins().ushr(left, amount);
                let wide = self.builder.ins().uextend(types::I64, shifted);
                let fits = self.builder.ins().icmp_imm_s(
                    IntCC::SignedLessThanOrEqual,
                    wide,
                    i64::from(i32::MAX),
                );
                let boxed = self.tagged_int32(shifted);
                let number = self.builder.ins().fcvt_from_uint(types::F64, shifted);
                let double = self.double_word(number);
                self.builder.ins().select(fits, boxed, double)
            }
            _ => {
                let condition = self.builder.ins().icmp(int_compare(op), left, right);
                self.boolean_word(condition)
            }
        }
    }

    /// The inline `f64` operation, matching `number_value` for add, subtract,
    /// and multiply, `Value::number` (never compacted) for divide, and the
    /// quiet float comparisons for the relational and strict operators.
    fn emit_double_binary(&mut self, op: BinaryOp, left: Value, right: Value) -> Value {
        match op {
            BinaryOp::Add | BinaryOp::Subtract | BinaryOp::Multiply => {
                let number = match op {
                    BinaryOp::Add => self.builder.ins().fadd(left, right),
                    BinaryOp::Subtract => self.builder.ins().fsub(left, right),
                    _ => self.builder.ins().fmul(left, right),
                };
                self.compacted_number_word(number)
            }
            BinaryOp::Divide => {
                let number = self.builder.ins().fdiv(left, right);
                self.double_word(number)
            }
            _ => {
                let condition = self.builder.ins().fcmp(float_compare(op), left, right);
                self.boolean_word(condition)
            }
        }
    }

    /// Emits the optimized numeric indexed read, or returns `false` when the
    /// site's profile is not numeric.
    ///
    /// The helper is the guard: it inspects only the receiver and index words
    /// and answers the speculation trap before any effect, so a non-array, a
    /// hole, or an out-of-range index resumes the interpreter with nothing
    /// written.
    pub(super) fn emit_speculated_indexed_get(
        &mut self,
        pc: usize,
        dst: Register,
        object: Register,
        key: Register,
    ) -> bool {
        let Some(profile) = self.speculation_profile(pc) else {
            return false;
        };
        if !profile.is_numeric() {
            return false;
        }
        let handles = self.load_handles();
        let object_word = self.load_register(handles, object);
        let key_word = self.load_register(handles, key);
        let tag = self.call_helper(
            Helper::ArrayGetNumber,
            &[self.frame, object_word, key_word, self.out],
        );
        self.route_completion(pc, tag, Some(dst));
        true
    }

    /// Emits the optimized numeric indexed write, or returns `false` when the
    /// site's profile is not numeric.
    ///
    /// Inline register checks reject non-`Int32` keys and non-numeric values
    /// before entering the helper; `bamts_array_set_number` then verifies that
    /// the receiver is a packed numeric array and `index` is strictly in
    /// bounds, answering `TRAP_SPECULATION` before any mutation when a guard
    /// misses.
    pub(super) fn emit_speculated_indexed_set(
        &mut self,
        pc: usize,
        object: Register,
        key: Register,
        value: Register,
    ) -> bool {
        let Some(profile) = self.speculation_profile(pc) else {
            return false;
        };
        if !profile.is_numeric() {
            return false;
        }
        let handles = self.load_handles();
        let object_word = self.load_register(handles, object);
        let key_word = self.load_register(handles, key);
        let value_word = self.load_register(handles, value);
        let ok_key = self.is_int32_word(key_word);
        let ok_value = self.is_numeric_word(value_word);
        let ok = self.builder.ins().band(ok_key, ok_value);
        self.speculation_guard(ok);
        let tag = self.call_helper(
            Helper::ArraySetNumber,
            &[self.frame, object_word, key_word, value_word, self.out],
        );
        self.route_completion(pc, tag, None);
        true
    }
}

/// Which guarded fast path an optimized site lowers to.
#[cfg(feature = "host-jit")]
#[derive(Clone, Copy)]
enum SpeculativePlan {
    /// Both operands are boxed `int32` words.
    Int32,
    /// Both operands are numbers (`int32` or double).
    Double,
}

/// The fast path a profile and operator select, or `None` for a helper call.
#[cfg(feature = "host-jit")]
fn speculative_plan(
    op: BinaryOp,
    profile: bamts_native::tiering::SiteProfile,
) -> Option<SpeculativePlan> {
    if profile.is_int32_only() && int32_operator(op) {
        return Some(SpeculativePlan::Int32);
    }
    if profile.is_numeric() && double_operator(op) {
        return Some(SpeculativePlan::Double);
    }
    None
}

/// True for the operators whose `int32` form is exact on boxed operands.
#[cfg(feature = "host-jit")]
const fn int32_operator(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add
            | BinaryOp::Subtract
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::UnsignedShiftRight
            | BinaryOp::LessThan
            | BinaryOp::LessThanOrEqual
            | BinaryOp::GreaterThan
            | BinaryOp::GreaterThanOrEqual
            | BinaryOp::StrictEqual
            | BinaryOp::StrictNotEqual
    )
}

/// True for the operators whose `f64` form is exact on numeric operands.
#[cfg(feature = "host-jit")]
const fn double_operator(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Add
            | BinaryOp::Subtract
            | BinaryOp::Multiply
            | BinaryOp::Divide
            | BinaryOp::LessThan
            | BinaryOp::LessThanOrEqual
            | BinaryOp::GreaterThan
            | BinaryOp::GreaterThanOrEqual
            | BinaryOp::StrictEqual
            | BinaryOp::StrictNotEqual
    )
}

/// The integer comparison for a comparison operator, for operands that already
/// proved they are boxed `int32` words.
#[cfg(feature = "host-jit")]
const fn int_compare(op: BinaryOp) -> IntCC {
    match op {
        BinaryOp::LessThan => IntCC::SignedLessThan,
        BinaryOp::LessThanOrEqual => IntCC::SignedLessThanOrEqual,
        BinaryOp::GreaterThan => IntCC::SignedGreaterThan,
        BinaryOp::GreaterThanOrEqual => IntCC::SignedGreaterThanOrEqual,
        BinaryOp::StrictEqual => IntCC::Equal,
        _ => IntCC::NotEqual,
    }
}

/// The quiet float comparison for a comparison operator. Every arm returns
/// false for an unordered pair, exactly like `f64::partial_cmp`.
#[cfg(feature = "host-jit")]
const fn float_compare(op: BinaryOp) -> FloatCC {
    match op {
        BinaryOp::LessThan => FloatCC::LessThan,
        BinaryOp::LessThanOrEqual => FloatCC::LessThanOrEqual,
        BinaryOp::GreaterThan => FloatCC::GreaterThan,
        BinaryOp::GreaterThanOrEqual => FloatCC::GreaterThanOrEqual,
        BinaryOp::StrictEqual => FloatCC::Equal,
        _ => FloatCC::NotEqual,
    }
}

/// The byte offset of a register slot within the handles array. [`validate_slots`]
/// proves `register_count * 8` fits `i32`, so this conversion never truncates.
/// A slot offset is a full 32-bit displacement, so register ids past 127 scale
/// linearly without any special path.
pub(super) fn register_offset(register: Register) -> i32 {
    i32::try_from(i64::from(register.get()) * VALUE_BYTES).expect("register slot offset fits i32")
}
