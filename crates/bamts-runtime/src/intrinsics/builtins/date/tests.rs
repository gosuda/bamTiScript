use super::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use super::super::test_support::{blank_program, ordinary_object};
use crate::Limits;
use crate::intrinsics::{BuiltinDef, native_function};

struct ControlledHost {
    zone: &'static str,
}

impl Host for ControlledHost {
    fn env(&self, name: &str) -> Option<&str> {
        (name == "TZ").then_some(self.zone)
    }

    fn now_ms(&mut self) -> u64 {
        1_704_067_200_123
    }
}

fn machine<'a>(
    module: &'a bamts_bytecode::Program<bamts_bytecode::Verified>,
    host: &'a mut ControlledHost,
) -> Machine<'a, ControlledHost> {
    Machine::new(module, host, Limits::default())
}

fn invoke_date(
    machine: &mut Machine<'_, ControlledHost>,
    args: &[Value],
    constructing: bool,
) -> Value {
    let constructor = machine
        .intrinsics
        .global("Date")
        .expect("Date is installed");
    let index = machine.runtime_slot(constructor).unwrap().unwrap();
    let HeapEntry::NativeFunction {
        callable: crate::NativeCallable::Builtin(id),
        ..
    } = machine.heap[index]
    else {
        panic!("Date constructor is native")
    };
    let BuiltinOutcome::Value(value) = machine
        .call_builtin(id, Value::UNDEFINED, args, constructing)
        .expect("Date invocation succeeds")
    else {
        panic!("Date invocation returns a value")
    };
    value
}

fn construct_date(machine: &mut Machine<'_, ControlledHost>, args: &[Value]) -> Value {
    invoke_date(machine, args, true)
}

fn call(
    machine: &mut Machine<'_, ControlledHost>,
    receiver: Value,
    name: &str,
    args: &[Value],
) -> Result<Value, EvalFailure> {
    let function = machine.get_named_property(receiver, name)?;
    machine.call_value(function, receiver, args)
}

fn static_call(
    machine: &mut Machine<'_, ControlledHost>,
    name: &str,
    args: &[Value],
) -> Result<Value, EvalFailure> {
    let constructor = machine
        .intrinsics
        .global("Date")
        .expect("Date is installed");
    call(machine, constructor, name, args)
}

fn us_eastern() -> TimeZoneRule {
    TimeZoneRule::parse("EST5EDT,M3.2.0/2,M11.1.0/2").unwrap()
}

#[test]
fn leap_years_and_month_overflow_follow_gregorian_calendar() {
    assert_eq!(days_in_month(2000, 2), 29);
    assert_eq!(days_in_month(1900, 2), 28);
    assert_eq!(days_in_month(2024, 2), 29);
    assert_eq!(
        iso_string(make_date(make_day(2024.0, 1.0, 29.0), 0.0)).unwrap(),
        "2024-02-29T00:00:00.000Z"
    );
    assert_eq!(
        iso_string(make_date(make_day(2024.0, 12.0, 1.0), 0.0)).unwrap(),
        "2025-01-01T00:00:00.000Z"
    );
    assert_eq!(
        iso_string(make_date(make_day(2024.0, 1.0, 0.0), 0.0)).unwrap(),
        "2024-01-31T00:00:00.000Z"
    );
    assert_eq!(
        iso_string(make_date(make_day(2024.0, 13.0, 1.0), 0.0)).unwrap(),
        "2025-02-01T00:00:00.000Z"
    );
}

#[test]
fn negative_epochs_use_floor_not_truncating_division() {
    assert_eq!(iso_string(-1.0).unwrap(), "1969-12-31T23:59:59.999Z");
    assert_eq!(year_from_time(-1.0), 1969);
    assert_eq!(month_from_time(-1.0), 11);
    assert_eq!(hour_from_time(-1.0), 23);
}

#[test]
fn time_clip_pins_bounds_non_finite_fraction_and_negative_zero() {
    assert_eq!(time_clip(8_640_000_000_000_000.0), 8_640_000_000_000_000.0);
    assert_eq!(
        time_clip(-8_640_000_000_000_000.0),
        -8_640_000_000_000_000.0
    );
    assert!(time_clip(8_640_000_000_000_001.0).is_nan());
    assert!(time_clip(f64::INFINITY).is_nan());
    assert!(time_clip(f64::NAN).is_nan());
    assert_eq!(time_clip(1.9), 1.0);
    let zero = time_clip(-0.5);
    assert_eq!(zero, 0.0);
    assert!(zero.is_sign_positive());
    assert_eq!(year_from_time(MAX_TIME_VALUE), 275_760);
    assert_eq!(year_from_time(-MAX_TIME_VALUE), -271_821);
}

#[test]
fn make_time_and_invalid_values_propagate() {
    assert_eq!(make_time(24.0, 0.0, 0.0, 0.0), MS_PER_DAY);
    assert_eq!(make_time(-1.0, 0.0, 0.0, 0.0), -MS_PER_HOUR);
    assert!(make_time(f64::NAN, 0.0, 0.0, 0.0).is_nan());
    assert!(make_day(2024.0, f64::INFINITY, 1.0).is_nan());
    assert!(iso_string(f64::NAN).is_none());
    assert_eq!(
        date_string(f64::NAN, &TimeZoneRule::utc(), DateStringKind::Full),
        "Invalid Date"
    );
}

#[test]
fn utc_components_are_exact_and_two_digit_years_are_annex_b_compatible() {
    assert_eq!(
        components_to_time(&[1970.0], &TimeZoneRule::utc(), false),
        0.0
    );
    assert_eq!(
        components_to_time(&[2024.0, 0.0, 1.0], &TimeZoneRule::utc(), false),
        1_704_067_200_000.0
    );
    assert_eq!(
        iso_string(components_to_time(
            &[99.0, 0.0, 1.0],
            &TimeZoneRule::utc(),
            false
        ))
        .unwrap(),
        "1999-01-01T00:00:00.000Z"
    );
    assert_eq!(
        iso_string(components_to_time(
            &[0.0, 0.0, 1.0],
            &TimeZoneRule::utc(),
            false
        ))
        .unwrap(),
        "1900-01-01T00:00:00.000Z"
    );
    assert_eq!(
        iso_string(components_to_time(
            &[100.0, 0.0, 1.0],
            &TimeZoneRule::utc(),
            false
        ))
        .unwrap(),
        "0100-01-01T00:00:00.000Z"
    );
}

#[test]
fn controlled_fixed_timezone_is_exact() {
    let zone = TimeZoneRule::fixed(-300).unwrap();
    let epoch = 1_704_067_200_000.0;
    assert_eq!(hour_from_time(zone.local_time(epoch)), 19);
    assert_eq!(-zone.offset_at_utc(epoch) / 60, 300);
    assert_eq!(
        date_string(epoch, &zone, DateStringKind::Full),
        "Sun Dec 31 2023 19:00:00 GMT-0500 (UTC-05:00)"
    );
}

#[test]
fn dst_boundaries_and_local_disambiguation_are_controlled() {
    let zone = us_eastern();
    let spring = parse_iso("2024-03-10T07:00:00Z", &zone).unwrap();
    assert_eq!(hour_from_time(zone.local_time(spring - 1.0)), 1);
    assert_eq!(hour_from_time(zone.local_time(spring)), 3);
    let fall = parse_iso("2024-11-03T06:00:00Z", &zone).unwrap();
    assert_eq!(hour_from_time(zone.local_time(fall - 1.0)), 1);
    assert_eq!(hour_from_time(zone.local_time(fall)), 1);
    assert_eq!(
        zone.utc_time(parse_iso("2024-11-03T01:30:00Z", &TimeZoneRule::utc()).unwrap()),
        parse_iso("2024-11-03T05:30:00Z", &TimeZoneRule::utc()).unwrap()
    );
    assert_eq!(
        zone.utc_time(parse_iso("2024-03-10T02:30:00Z", &TimeZoneRule::utc()).unwrap()),
        parse_iso("2024-03-10T07:30:00Z", &TimeZoneRule::utc()).unwrap()
    );
}

#[test]
fn iso_date_only_is_utc_but_offsetless_date_time_is_local() {
    let zone = TimeZoneRule::fixed(-300).unwrap();
    assert_eq!(parse_iso("1970-01-01", &zone), Some(0.0));
    assert_eq!(
        parse_iso("1970-01-01T00:00:00", &zone),
        Some(5.0 * MS_PER_HOUR)
    );
    assert_eq!(
        parse_iso("1970-01-01T00:00:00-05:00", &zone),
        Some(5.0 * MS_PER_HOUR)
    );
    assert_eq!(parse_iso("1970-01-01T24:00:00Z", &zone), Some(MS_PER_DAY));
    assert_eq!(parse_iso("-000000-01-01T00:00:00Z", &zone), None);
    assert_eq!(
        parse_date_text("01/01/49", &zone),
        parse_iso("2049-01-01T00:00:00", &zone)
    );
    assert_eq!(
        parse_date_text("01/01/50", &zone),
        parse_iso("1950-01-01T00:00:00", &zone)
    );
}

#[test]
fn emitted_iso_utc_and_local_strings_parse_back() {
    let zone = TimeZoneRule::fixed(-300).unwrap();
    let time = 1_704_067_200_000.0;
    assert!(!date_text_uses_local_zone("1970-01-01"));
    assert!(!date_text_uses_local_zone("1970-01-01T00:00:00Z"));
    assert!(!date_text_uses_local_zone("1970-01-01T00:00:00-05:00"));
    assert!(date_text_uses_local_zone("1970-01-01T00:00:00"));
    assert!(date_text_uses_local_zone("01/01/70"));
    assert_eq!(
        parse_date_text(&iso_string(time).unwrap(), &zone),
        Some(time)
    );
    assert_eq!(parse_date_text(&utc_string(time), &zone), Some(time));
    assert_eq!(
        parse_date_text(&date_string(time, &zone, DateStringKind::Full), &zone),
        Some(time)
    );
}

#[test]
fn unsupported_iana_zone_is_typed_not_silently_utc() {
    assert_eq!(
        TimeZoneRule::parse("America/New_York"),
        Err(DateHostError::UnsupportedTimeZone(
            "America/New_York".to_owned()
        ))
    );
    assert!(TimeZoneRule::parse("EST5EDT,M3.2.0/2,M11.1.0/2").is_ok());
    struct NoZone;
    impl Host for NoZone {}
    assert_eq!(
        TimeZoneRule::from_host(&NoZone),
        Err(DateHostError::UnsupportedTimeZone(
            "<host default>".to_owned()
        ))
    );
}

#[test]
fn installed_surface_has_spec_lengths_and_descriptors() {
    let module = blank_program("<date descriptors>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let constructor = machine.intrinsics.global("Date").unwrap();
    let date_prototype = machine.intrinsics.builtins.date_prototype();
    let prototype_key = PropertyKey::Named(machine.intern_str("prototype"));
    let Property::Data {
        writable,
        enumerable,
        configurable,
        ..
    } = machine
        .own_descriptor(constructor, &prototype_key)
        .unwrap()
        .unwrap()
    else {
        panic!("Date.prototype is a data property")
    };
    assert!(!writable);
    assert!(!enumerable);
    assert!(!configurable);
    for (owner, name, expected) in [
        (constructor, "length", 7),
        (constructor, "parse", 1),
        (constructor, "UTC", 7),
        (machine.intrinsics.builtins.date_prototype(), "setHours", 4),
        (
            machine.intrinsics.builtins.date_prototype(),
            "setFullYear",
            3,
        ),
        (
            machine.intrinsics.builtins.date_prototype(),
            "toISOString",
            0,
        ),
    ] {
        let function = if name == "length" {
            owner
        } else {
            machine.get_named_property(owner, name).unwrap()
        };
        assert_eq!(
            value_number(machine.get_named_property(function, "length").unwrap()),
            f64::from(expected),
            "{name}"
        );
    }
    assert_eq!(
        machine
            .get_named_property(date_prototype, "toGMTString")
            .unwrap(),
        machine
            .get_named_property(date_prototype, "toUTCString")
            .unwrap()
    );
}

#[test]
fn runtime_invalid_date_propagates_and_iso_throws() {
    let module = blank_program("<invalid date>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let invalid = construct_date(&mut machine, &[Value::number(f64::NAN)]);
    assert!(value_number(call(&mut machine, invalid, "getUTCFullYear", &[]).unwrap()).is_nan());
    let date_prototype = machine.intrinsics.builtins.date_prototype();
    assert!(value_number(call(&mut machine, date_prototype, "getTime", &[]).unwrap()).is_nan());
    let text = call(&mut machine, invalid, "toString", &[]).unwrap();
    assert!(machine.string_value(text).unwrap().eq_ascii("Invalid Date"));
    assert!(matches!(
        call(&mut machine, invalid, "toISOString", &[]),
        Err(EvalFailure::Throw(crate::ThrowOrigin::RangeError { .. }))
    ));
    assert_eq!(
        call(&mut machine, invalid, "toJSON", &[]).unwrap(),
        Value::NULL
    );
}

#[test]
fn runtime_utc_setters_and_annex_b_years_are_exact() {
    let module = blank_program("<date setters>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    assert_eq!(
        value_number(static_call(&mut machine, "UTC", &[Value::int32(1970)]).unwrap()),
        0.0
    );
    assert!(value_number(static_call(&mut machine, "UTC", &[]).unwrap()).is_nan());
    let date = construct_date(&mut machine, &[Value::int32(0)]);
    call(&mut machine, date, "setYear", &[Value::int32(99)]).unwrap();
    assert_eq!(
        value_number(call(&mut machine, date, "getFullYear", &[]).unwrap()),
        1999.0
    );
    call(&mut machine, date, "setUTCMonth", &[Value::int32(13)]).unwrap();
    assert_eq!(
        value_number(call(&mut machine, date, "getUTCFullYear", &[]).unwrap()),
        2000.0
    );
    assert_eq!(
        value_number(call(&mut machine, date, "getUTCMonth", &[]).unwrap()),
        1.0
    );
    assert!(value_number(call(&mut machine, date, "setUTCDate", &[]).unwrap()).is_nan());
}

#[test]
fn runtime_getters_observe_controlled_dst_boundary() {
    let module = blank_program("<date dst>");
    let mut host = ControlledHost {
        zone: "EST5EDT,M3.2.0/2,M11.1.0/2",
    };
    let mut machine = machine(&module, &mut host);
    let before = construct_date(
        &mut machine,
        &[Value::number(
            parse_iso("2024-03-10T06:59:59.999Z", &TimeZoneRule::utc()).unwrap(),
        )],
    );
    let after = construct_date(
        &mut machine,
        &[Value::number(
            parse_iso("2024-03-10T07:00:00.000Z", &TimeZoneRule::utc()).unwrap(),
        )],
    );
    assert_eq!(
        value_number(call(&mut machine, before, "getHours", &[]).unwrap()),
        1.0
    );
    assert_eq!(
        value_number(call(&mut machine, after, "getHours", &[]).unwrap()),
        3.0
    );
    assert_eq!(
        value_number(call(&mut machine, before, "getTimezoneOffset", &[]).unwrap()),
        300.0
    );
    assert_eq!(
        value_number(call(&mut machine, after, "getTimezoneOffset", &[]).unwrap()),
        240.0
    );
}

/// With no `timeZone` option, a format is in the fixed offset of the host, as
/// `getHours` is. Before, `toLocaleTimeString` was in UTC whatever the host said.
#[test]
fn locale_strings_are_in_the_fixed_offset_of_the_host() {
    let module = blank_program("<date locale zone>");
    for (zone, hours, time, date, resolved) in [
        ("UTC", 23.0, "11:30:00 PM", "1/15/2026", "UTC"),
        ("+02:00", 1.0, "1:30:00 AM", "1/16/2026", "+02:00"),
        ("UTC-05:30", 18.0, "6:00:00 PM", "1/15/2026", "-05:30"),
        // POSIX allows an offset of 24 hours, which no format can hold.
        ("XYZ24", 23.0, "11:30:00 PM", "1/15/2026", "UTC"),
    ] {
        let mut host = ControlledHost { zone };
        let mut machine = machine(&module, &mut host);
        let instant = parse_iso("2026-01-15T23:30:00.000Z", &TimeZoneRule::utc()).unwrap();
        let value = construct_date(&mut machine, &[Value::number(instant)]);
        assert_eq!(
            value_number(call(&mut machine, value, "getHours", &[]).unwrap()),
            hours,
            "{zone}"
        );
        let locale = allocate_string(&mut machine, EcmaString::encode("en-US")).unwrap();
        // The space before AM or PM is U+202F.
        let shown = |machine: &mut Machine<'_, ControlledHost>, method: &str, args: &[Value]| {
            let text = call(machine, value, method, args).unwrap();
            let text = machine.string_value(text).unwrap().to_utf8_lossy();
            text.replace('\u{202f}', " ")
        };
        assert_eq!(
            shown(&mut machine, "toLocaleTimeString", &[locale]),
            time,
            "{zone}"
        );
        assert_eq!(
            shown(&mut machine, "toLocaleDateString", &[locale]),
            date,
            "{zone}"
        );
        assert_eq!(
            shown(&mut machine, "toLocaleString", &[locale]),
            format!("{date}, {time}"),
            "{zone}"
        );
        // An explicit option wins over the host.
        let options = ordinary_object(&mut machine);
        let utc = allocate_string(&mut machine, EcmaString::encode("UTC")).unwrap();
        machine.set_data_property(options, "timeZone", utc).unwrap();
        assert_eq!(
            shown(&mut machine, "toLocaleTimeString", &[locale, options]),
            "11:30:00 PM",
            "{zone}"
        );
        // A new format reports the zone that it took from the host.
        let intl = machine.intrinsics.global("Intl").unwrap();
        let constructor = machine.get_named_property(intl, "DateTimeFormat").unwrap();
        let format = machine.construct_value(constructor, &[]).unwrap();
        let options = call(&mut machine, format, "resolvedOptions", &[]).unwrap();
        let time_zone = machine.get_named_property(options, "timeZone").unwrap();
        assert_eq!(
            machine.string_value(time_zone).unwrap().to_utf8_lossy(),
            resolved,
            "{zone}"
        );
    }
}

static COERCION_STEP: AtomicUsize = AtomicUsize::new(0);

fn first_value_of(
    _machine: &mut Machine<'_, ControlledHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    assert_eq!(COERCION_STEP.fetch_add(1, Ordering::SeqCst), 0);
    Ok(BuiltinOutcome::Value(Value::int32(1)))
}

fn second_value_of(
    _machine: &mut Machine<'_, ControlledHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    assert_eq!(COERCION_STEP.fetch_add(1, Ordering::SeqCst), 1);
    Ok(BuiltinOutcome::Value(Value::int32(2)))
}

#[test]
fn setter_coerces_all_supplied_arguments_before_invalid_propagation() {
    COERCION_STEP.store(0, Ordering::SeqCst);
    let module = blank_program("<date coercion order>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let invalid = construct_date(&mut machine, &[Value::number(f64::NAN)]);
    let first = ordinary_object(&mut machine);
    let second = ordinary_object(&mut machine);
    for (object, name, handler) in [
        (
            first,
            "first",
            first_value_of as BuiltinHandler<ControlledHost>,
        ),
        (
            second,
            "second",
            second_value_of as BuiltinHandler<ControlledHost>,
        ),
    ] {
        let id = machine.intrinsics.builtins.register(BuiltinDef {
            name,
            length: 0,
            handler,
        });
        let function = native_function(
            &mut machine.heap,
            &mut machine.atoms,
            &mut machine.shapes,
            id,
            name,
            0,
        );
        machine
            .set_data_property(object, "valueOf", function)
            .unwrap();
    }
    let value = call(&mut machine, invalid, "setHours", &[first, second]).unwrap();
    assert!(value_number(value).is_nan());
    assert_eq!(COERCION_STEP.load(Ordering::SeqCst), 2);
}

#[test]
fn a_setter_on_an_invalid_date_leaves_the_stored_time_alone() {
    let module = blank_program("<date invalid setter>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let date = construct_date(&mut machine, &[Value::number(f64::NAN)]);
    let result = call(&mut machine, date, "setUTCHours", &[Value::int32(1)]).unwrap();
    assert!(value_number(result).is_nan());
    assert!(value_number(call(&mut machine, date, "getTime", &[]).unwrap()).is_nan());
}

#[test]
fn years_print_with_four_digits_and_a_sign() {
    assert_eq!(year_string(20), "0020");
    assert_eq!(year_string(-1), "-0001");
    assert_eq!(year_string(12345), "12345");
}

static RECEIVER_ARGUMENT_COERCED: AtomicBool = AtomicBool::new(false);

fn receiver_order_value_of(
    _machine: &mut Machine<'_, ControlledHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    RECEIVER_ARGUMENT_COERCED.store(true, Ordering::SeqCst);
    Ok(BuiltinOutcome::Value(Value::int32(1)))
}

#[test]
fn setters_validate_receiver_before_argument_coercion() {
    let module = blank_program("<date setter receiver order>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let receiver = ordinary_object(&mut machine);
    let argument = ordinary_object(&mut machine);
    let value_of = native(&mut machine, "valueOf", receiver_order_value_of);
    machine
        .set_data_property(argument, "valueOf", value_of)
        .unwrap();
    let prototype = machine.intrinsics.builtins.date_prototype();

    for name in ["setTime", "setHours", "setFullYear", "setYear"] {
        RECEIVER_ARGUMENT_COERCED.store(false, Ordering::SeqCst);
        let setter = machine.get_named_property(prototype, name).unwrap();
        assert!(matches!(
            machine.call_value(setter, receiver, &[argument]),
            Err(EvalFailure::Throw(crate::ThrowOrigin::TypeError { .. }))
        ));
        assert!(
            !RECEIVER_ARGUMENT_COERCED.load(Ordering::SeqCst),
            "{name} must validate thisTimeValue before coercing arguments"
        );
    }
}

static GENERIC_VALUE_OF_CALLED: AtomicBool = AtomicBool::new(false);
static DATE_VALUE_OF_CALLED: AtomicBool = AtomicBool::new(false);

fn native(
    machine: &mut Machine<'_, ControlledHost>,
    name: &'static str,
    handler: BuiltinHandler<ControlledHost>,
) -> Value {
    let id = machine.intrinsics.builtins.register(BuiltinDef {
        name,
        length: 0,
        handler,
    });
    native_function(
        &mut machine.heap,
        &mut machine.atoms,
        &mut machine.shapes,
        id,
        name,
        0,
    )
}

fn generic_value_of(
    _machine: &mut Machine<'_, ControlledHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    GENERIC_VALUE_OF_CALLED.store(true, Ordering::SeqCst);
    Ok(BuiltinOutcome::Value(Value::int32(12_345)))
}

fn date_value_of_override(
    _machine: &mut Machine<'_, ControlledHost>,
    _this: Value,
    _args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    DATE_VALUE_OF_CALLED.store(true, Ordering::SeqCst);
    Ok(BuiltinOutcome::Value(Value::int32(99_999)))
}

#[test]
fn call_form_ignores_arguments_and_uses_controlled_host_clock() {
    let module = blank_program("<Date call form>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let garbage = allocate_string(&mut machine, EcmaString::encode("not a date")).unwrap();
    for args in [&[][..], &[Value::int32(0)][..], &[garbage][..]] {
        let value = invoke_date(&mut machine, args, false);
        assert!(
            machine
                .string_value(value)
                .unwrap()
                .eq_ascii("Mon Jan 01 2024 00:00:00 GMT+0000 (UTC)")
        );
    }
}

#[test]
fn one_argument_copies_valid_and_invalid_date_values() {
    let module = blank_program("<Date copy>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let valid = construct_date(&mut machine, &[Value::int32(0)]);
    let valid_copy = construct_date(&mut machine, &[valid]);
    assert_eq!(date_time(&machine, valid_copy).unwrap(), 0.0);
    let invalid = construct_date(&mut machine, &[Value::number(f64::NAN)]);
    let invalid_copy = construct_date(&mut machine, &[invalid]);
    assert!(date_time(&machine, invalid_copy).unwrap().is_nan());
}

#[test]
fn one_argument_observes_generic_object_value_of() {
    GENERIC_VALUE_OF_CALLED.store(false, Ordering::SeqCst);
    let module = blank_program("<Date object coercion>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let source = ordinary_object(&mut machine);
    let value_of = native(&mut machine, "valueOf", generic_value_of);
    machine
        .set_data_property(source, "valueOf", value_of)
        .unwrap();
    let copy = construct_date(&mut machine, &[source]);
    assert!(GENERIC_VALUE_OF_CALLED.load(Ordering::SeqCst));
    assert_eq!(date_time(&machine, copy).unwrap(), 12_345.0);
}

#[test]
fn one_argument_date_copy_skips_overridden_value_of() {
    DATE_VALUE_OF_CALLED.store(false, Ordering::SeqCst);
    let module = blank_program("<Date internal-slot copy>");
    let mut host = ControlledHost { zone: "UTC" };
    let mut machine = machine(&module, &mut host);
    let source = construct_date(&mut machine, &[Value::int32(0)]);
    let value_of = native(&mut machine, "valueOf", date_value_of_override);
    machine
        .set_data_property(source, "valueOf", value_of)
        .unwrap();
    let copy = construct_date(&mut machine, &[source]);
    assert!(!DATE_VALUE_OF_CALLED.load(Ordering::SeqCst));
    assert_eq!(date_time(&machine, copy).unwrap(), 0.0);
}

#[test]
fn iso_parser_retains_legacy_acceptance_and_rejection_vectors() {
    let zone = TimeZoneRule::utc();
    for (text, expected) in [
        ("+006024-02-29T23:59:59.123Z", "6024-02-29T23:59:59.123Z"),
        ("+010000-01-01T00:00:00.000Z", "+010000-01-01T00:00:00.000Z"),
        ("-000001-01-01T00:00:00.000Z", "-000001-01-01T00:00:00.000Z"),
    ] {
        let milliseconds = parse_date_text(text, &zone).expect(text);
        assert_eq!(
            iso_string(milliseconds).as_deref(),
            Some(expected),
            "{text}"
        );
    }
    for text in [
        "2024-02-30T00:00:00.000Z",
        "2023-02-29T00:00:00.000Z",
        "2024-01-01T24:00:00.001Z",
        "2024-01-01T00:60:00.000Z",
        "2024-01-01T00:00:60.000Z",
        "2024-01-01T00:00:00.Z",
        "2024-01-01 00:00:00.000Z",
        "-000000-01-01T00:00:00.000Z",
    ] {
        assert_eq!(parse_date_text(text, &zone), None, "{text}");
    }
}
