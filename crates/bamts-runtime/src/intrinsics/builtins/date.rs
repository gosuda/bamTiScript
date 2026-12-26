use crate::heap::Heap;
use std::collections::BTreeMap;
use std::fmt;

use bamts_bytecode::EcmaString;
use bamts_native::Value;

use super::{
    allocate_string, define_data, install_constructor_function, install_function, range_error,
    type_error, value_number,
};
use crate::intl::date_time_format::{DefaultComponents, RequiredComponents};
use crate::intrinsics::{BuiltinHandler, BuiltinOutcome, BuiltinTable};
use crate::{EvalFailure, HeapEntry, Host, Machine, Property, PropertyKey, PropertyMap};

const MS_PER_SECOND: f64 = 1_000.0;
const MS_PER_MINUTE: f64 = 60_000.0;
const MS_PER_HOUR: f64 = 3_600_000.0;
const MS_PER_DAY: f64 = 86_400_000.0;
const MAX_TIME_VALUE: f64 = 8_640_000_000_000_000.0;

/// Host timezone configurations understood by the runtime without a bundled tzdb.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum DateHostError {
    UnsupportedTimeZone(String),
    InvalidTimeZone(String),
}

impl fmt::Display for DateHostError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedTimeZone(zone) => {
                write!(
                    formatter,
                    "timezone {zone:?} requires an unavailable timezone database"
                )
            }
            Self::InvalidTimeZone(zone) => write!(formatter, "invalid POSIX timezone {zone:?}"),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TransitionRule {
    month: u8,
    week: u8,
    weekday: u8,
    seconds: i32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TimeZoneRule {
    Fixed {
        offset_seconds: i32,
        name: String,
    },
    Dst {
        standard_offset_seconds: i32,
        daylight_offset_seconds: i32,
        standard_name: String,
        daylight_name: String,
        start: TransitionRule,
        end: TransitionRule,
    },
}

impl TimeZoneRule {
    pub(crate) fn utc() -> Self {
        Self::Fixed {
            offset_seconds: 0,
            name: "UTC".to_owned(),
        }
    }

    #[cfg(test)]
    pub(crate) fn fixed(offset_minutes: i32) -> Result<Self, DateHostError> {
        if !(-1_439..=1_439).contains(&offset_minutes) {
            return Err(DateHostError::InvalidTimeZone(offset_minutes.to_string()));
        }
        Ok(Self::Fixed {
            offset_seconds: offset_minutes * 60,
            name: offset_name(offset_minutes * 60),
        })
    }

    pub(crate) fn parse(text: &str) -> Result<Self, DateHostError> {
        if matches!(text, "" | "UTC" | "Etc/UTC" | "GMT" | "Etc/GMT") {
            return Ok(Self::utc());
        }
        if let Some(offset) = parse_iso_offset(text.strip_prefix("UTC").unwrap_or(text)) {
            return Ok(Self::Fixed {
                offset_seconds: offset,
                name: offset_name(offset),
            });
        }
        parse_posix_zone(text)
    }
    pub(crate) fn from_host<H: Host>(host: &H) -> Result<Self, DateHostError> {
        match host.env("TZ") {
            None => Err(DateHostError::UnsupportedTimeZone(
                "<host default>".to_owned(),
            )),
            Some(zone)
                if zone.contains('/')
                    && !zone.contains(',')
                    && !matches!(zone, "Etc/UTC" | "Etc/GMT") =>
            {
                Err(DateHostError::UnsupportedTimeZone(zone.to_owned()))
            }
            Some(zone) => Self::parse(zone),
        }
    }

    fn offset_at_utc(&self, utc_ms: f64) -> i32 {
        match self {
            Self::Fixed { offset_seconds, .. } => *offset_seconds,
            Self::Dst {
                standard_offset_seconds,
                daylight_offset_seconds,
                start,
                end,
                ..
            } => {
                let year = year_from_time(utc_ms);
                let start_utc = transition_local_ms(year, *start)
                    - f64::from(*standard_offset_seconds) * MS_PER_SECOND;
                let end_utc = transition_local_ms(year, *end)
                    - f64::from(*daylight_offset_seconds) * MS_PER_SECOND;
                let daylight = if start_utc < end_utc {
                    utc_ms >= start_utc && utc_ms < end_utc
                } else {
                    utc_ms >= start_utc || utc_ms < end_utc
                };
                if daylight {
                    *daylight_offset_seconds
                } else {
                    *standard_offset_seconds
                }
            }
        }
    }

    fn local_time(&self, utc_ms: f64) -> f64 {
        utc_ms + f64::from(self.offset_at_utc(utc_ms)) * MS_PER_SECOND
    }

    /// Implements the spec's compatible local-time disambiguation: the earlier
    /// instant in a repeated interval, and the pre-transition offset in a gap.
    fn utc_time(&self, local_ms: f64) -> f64 {
        match self {
            Self::Fixed { offset_seconds, .. } => {
                local_ms - f64::from(*offset_seconds) * MS_PER_SECOND
            }
            Self::Dst {
                standard_offset_seconds,
                daylight_offset_seconds,
                ..
            } => {
                let standard = local_ms - f64::from(*standard_offset_seconds) * MS_PER_SECOND;
                let daylight = local_ms - f64::from(*daylight_offset_seconds) * MS_PER_SECOND;
                let standard_valid = self.offset_at_utc(standard) == *standard_offset_seconds;
                let daylight_valid = self.offset_at_utc(daylight) == *daylight_offset_seconds;
                match (standard_valid, daylight_valid) {
                    (true, true) => standard.min(daylight),
                    (true, false) => standard,
                    (false, true) => daylight,
                    (false, false) => standard.max(daylight),
                }
            }
        }
    }

    fn name_at_utc(&self, utc_ms: f64) -> &str {
        match self {
            Self::Fixed { name, .. } => name,
            Self::Dst {
                standard_offset_seconds,
                standard_name,
                daylight_name,
                ..
            } => {
                if self.offset_at_utc(utc_ms) == *standard_offset_seconds {
                    standard_name
                } else {
                    daylight_name
                }
            }
        }
    }
}

fn parse_posix_zone(text: &str) -> Result<TimeZoneRule, DateHostError> {
    let bytes = text.as_bytes();
    let std_end = bytes
        .iter()
        .position(|byte| byte.is_ascii_digit() || *byte == b'+' || *byte == b'-')
        .ok_or_else(|| DateHostError::UnsupportedTimeZone(text.to_owned()))?;
    if std_end < 3 {
        return Err(DateHostError::InvalidTimeZone(text.to_owned()));
    }
    let standard_name = &text[..std_end];
    let (west_seconds, after_standard) = parse_posix_offset(&text[std_end..])
        .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?;
    let standard_offset_seconds = -west_seconds;
    let remainder = &text[std_end + after_standard..];
    if remainder.is_empty() {
        return Ok(TimeZoneRule::Fixed {
            offset_seconds: standard_offset_seconds,
            name: standard_name.to_owned(),
        });
    }
    let dst_end = remainder
        .bytes()
        .position(|byte| byte.is_ascii_digit() || byte == b',' || byte == b'+' || byte == b'-')
        .unwrap_or(remainder.len());
    if dst_end < 3 {
        return Err(DateHostError::InvalidTimeZone(text.to_owned()));
    }
    let daylight_name = &remainder[..dst_end];
    let mut cursor = dst_end;
    let daylight_offset_seconds = if remainder.as_bytes().get(cursor) == Some(&b',') {
        standard_offset_seconds + 3_600
    } else {
        let (west, used) = parse_posix_offset(&remainder[cursor..])
            .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?;
        cursor += used;
        -west
    };
    let rules = remainder
        .get(cursor..)
        .and_then(|rest| rest.strip_prefix(','))
        .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?;
    let (start, end) = rules
        .split_once(',')
        .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?;
    Ok(TimeZoneRule::Dst {
        standard_offset_seconds,
        daylight_offset_seconds,
        standard_name: standard_name.to_owned(),
        daylight_name: daylight_name.to_owned(),
        start: parse_transition(start)
            .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?,
        end: parse_transition(end)
            .ok_or_else(|| DateHostError::InvalidTimeZone(text.to_owned()))?,
    })
}

fn parse_posix_offset(text: &str) -> Option<(i32, usize)> {
    let bytes = text.as_bytes();
    let mut cursor = 0;
    let sign = match bytes.first() {
        Some(b'+') => {
            cursor += 1;
            1
        }
        Some(b'-') => {
            cursor += 1;
            -1
        }
        _ => 1,
    };
    let start = cursor;
    while bytes.get(cursor).is_some_and(u8::is_ascii_digit) {
        cursor += 1;
    }
    if cursor == start {
        return None;
    }
    let hours: i32 = text[start..cursor].parse().ok()?;
    let mut minutes = 0;
    let mut seconds = 0;
    if bytes.get(cursor) == Some(&b':') {
        cursor += 1;
        let end = cursor + 2;
        minutes = text.get(cursor..end)?.parse().ok()?;
        cursor = end;
        if bytes.get(cursor) == Some(&b':') {
            cursor += 1;
            let end = cursor + 2;
            seconds = text.get(cursor..end)?.parse().ok()?;
            cursor = end;
        }
    }
    (minutes < 60 && seconds < 60 && hours <= 24)
        .then_some((sign * (hours * 3_600 + minutes * 60 + seconds), cursor))
}

fn parse_transition(text: &str) -> Option<TransitionRule> {
    let (date, time) = text.split_once('/').unwrap_or((text, "2"));
    let mut fields = date.strip_prefix('M')?.split('.');
    let month = fields.next()?.parse().ok()?;
    let week = fields.next()?.parse().ok()?;
    let weekday = fields.next()?.parse().ok()?;
    if fields.next().is_some()
        || !(1..=12).contains(&month)
        || !(1..=5).contains(&week)
        || weekday > 6
    {
        return None;
    }
    let (seconds, used) = parse_posix_offset(time)?;
    (used == time.len()).then_some(TransitionRule {
        month,
        week,
        weekday,
        seconds,
    })
}

fn parse_iso_offset(text: &str) -> Option<i32> {
    if text == "Z" || text == "+00:00" || text == "-00:00" {
        return Some(0);
    }
    let bytes = text.as_bytes();
    if bytes.len() != 6 || !matches!(bytes[0], b'+' | b'-') || bytes[3] != b':' {
        return None;
    }
    let hours: i32 = text[1..3].parse().ok()?;
    let minutes: i32 = text[4..6].parse().ok()?;
    if hours > 23 || minutes > 59 {
        return None;
    }
    let sign = if bytes[0] == b'-' { -1 } else { 1 };
    Some(sign * (hours * 3_600 + minutes * 60))
}

fn offset_name(offset_seconds: i32) -> String {
    let sign = if offset_seconds < 0 { '-' } else { '+' };
    let absolute = offset_seconds.unsigned_abs();
    format!(
        "UTC{sign}{:02}:{:02}",
        absolute / 3_600,
        absolute % 3_600 / 60
    )
}

fn transition_local_ms(year: i64, rule: TransitionRule) -> f64 {
    let month_start = make_day(year as f64, f64::from(rule.month - 1), 1.0);
    let first_weekday = week_day(month_start * MS_PER_DAY) as i64;
    let mut date = 1
        + (i64::from(rule.weekday) - first_weekday).rem_euclid(7)
        + 7 * (i64::from(rule.week) - 1);
    let month_days = days_in_month(year, i64::from(rule.month));
    if date > month_days {
        date -= 7;
    }
    make_date(
        make_day(year as f64, f64::from(rule.month - 1), date as f64),
        f64::from(rule.seconds) * MS_PER_SECOND,
    )
}

fn day(time: f64) -> f64 {
    (time / MS_PER_DAY).floor()
}
fn time_within_day(time: f64) -> f64 {
    time.rem_euclid(MS_PER_DAY)
}
fn is_leap_year(year: i64) -> bool {
    year.rem_euclid(4) == 0 && (year.rem_euclid(100) != 0 || year.rem_euclid(400) == 0)
}
fn day_from_year(year: i64) -> i64 {
    fn leap_years_before(year: i64) -> i64 {
        let prior = year - 1;
        prior.div_euclid(4) - prior.div_euclid(100) + prior.div_euclid(400)
    }
    365 * (year - 1970) + leap_years_before(year) - leap_years_before(1970)
}
fn year_from_time(time: f64) -> i64 {
    let days = day(time) as i64;
    let mut year = 1970 + days.div_euclid(365);
    while day_from_year(year) > days {
        year -= 1;
    }
    while day_from_year(year + 1) <= days {
        year += 1;
    }
    year
}
fn day_within_year(time: f64) -> i64 {
    day(time) as i64 - day_from_year(year_from_time(time))
}
fn month_from_time(time: f64) -> i64 {
    let mut remaining = day_within_year(time);
    let year = year_from_time(time);
    for month in 1..=12 {
        let count = days_in_month(year, month);
        if remaining < count {
            return month - 1;
        }
        remaining -= count;
    }
    unreachable!("day within year belongs to a month")
}
fn date_from_time(time: f64) -> i64 {
    let month = month_from_time(time);
    day_within_year(time)
        - (1..=month)
            .map(|m| days_in_month(year_from_time(time), m))
            .sum::<i64>()
        + 1
}
fn week_day(time: f64) -> u8 {
    (day(time) as i64 + 4).rem_euclid(7) as u8
}
fn hour_from_time(time: f64) -> i64 {
    (time_within_day(time) / MS_PER_HOUR).floor() as i64
}
fn min_from_time(time: f64) -> i64 {
    (time_within_day(time) / MS_PER_MINUTE).floor() as i64 % 60
}
fn sec_from_time(time: f64) -> i64 {
    (time_within_day(time) / MS_PER_SECOND).floor() as i64 % 60
}
fn ms_from_time(time: f64) -> i64 {
    time_within_day(time).floor() as i64 % 1_000
}
fn days_in_month(year: i64, month_one_based: i64) -> i64 {
    match month_one_based {
        2 if is_leap_year(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}
fn to_integer(value: f64) -> f64 {
    if value.is_nan() || value == 0.0 {
        value
    } else {
        value.trunc()
    }
}
fn make_time(hour: f64, minute: f64, second: f64, millisecond: f64) -> f64 {
    if ![hour, minute, second, millisecond]
        .iter()
        .all(|v| v.is_finite())
    {
        return f64::NAN;
    }
    to_integer(hour) * MS_PER_HOUR
        + to_integer(minute) * MS_PER_MINUTE
        + to_integer(second) * MS_PER_SECOND
        + to_integer(millisecond)
}
fn make_day(year: f64, month: f64, date: f64) -> f64 {
    if ![year, month, date].iter().all(|v| v.is_finite()) {
        return f64::NAN;
    }
    let year = to_integer(year);
    let month = to_integer(month);
    let date = to_integer(date);
    if year.abs() > 1_000_000.0 || month.abs() > 12_000_000.0 || date.abs() > 100_000_000.0 {
        return f64::NAN;
    }
    let normalized_year = year as i64 + (month as i64).div_euclid(12);
    let normalized_month = (month as i64).rem_euclid(12);
    (day_from_year(normalized_year)
        + (1..=normalized_month)
            .map(|m| days_in_month(normalized_year, m))
            .sum::<i64>()) as f64
        + date
        - 1.0
}
fn make_date(day_value: f64, time: f64) -> f64 {
    if !day_value.is_finite() || !time.is_finite() {
        f64::NAN
    } else {
        day_value * MS_PER_DAY + time
    }
}
fn time_clip(time: f64) -> f64 {
    if !time.is_finite() || time.abs() > MAX_TIME_VALUE {
        return f64::NAN;
    }
    let clipped = time.trunc();
    if clipped == 0.0 { 0.0 } else { clipped }
}

pub(super) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let prototype = super::super::ordinary_prototype(heap, builtins.object_prototype());
    let Some(bamts_native::Decoded::HeapRef(prototype_id)) = prototype.decode() else {
        unreachable!("Date prototype is a heap object")
    };
    heap[prototype_id.slot() as usize - 1] = HeapEntry::Date {
        time: f64::NAN,
        properties: PropertyMap::default(),
        prototype: Some(builtins.object_prototype()),
        extensible: true,
    };
    let constructor = install_constructor_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "Date",
            length: 7,
            handler: constructor::<H>,
        },
    );
    builtins.set_constructor_prototype(heap, atoms, shapes, constructor, prototype);
    builtins.set_date_prototype(prototype);

    for (name, length, handler) in [
        ("now", 0, now::<H> as BuiltinHandler<H>),
        ("parse", 1, parse::<H>),
        ("UTC", 7, utc::<H>),
    ] {
        let function = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length,
                handler,
            },
        );
        native_properties(heap, constructor).insert(
            shapes,
            named(atoms, name),
            builtin_property(function),
        );
    }

    let methods: &[(&str, u32, BuiltinHandler<H>)] = &[
        ("getTime", 0, get_time::<H>),
        ("valueOf", 0, get_time::<H>),
        ("getFullYear", 0, get_full_year::<H>),
        ("getUTCFullYear", 0, get_utc_full_year::<H>),
        ("getMonth", 0, get_month::<H>),
        ("getUTCMonth", 0, get_utc_month::<H>),
        ("getDate", 0, get_date::<H>),
        ("getUTCDate", 0, get_utc_date::<H>),
        ("getDay", 0, get_day::<H>),
        ("getUTCDay", 0, get_utc_day::<H>),
        ("getHours", 0, get_hours::<H>),
        ("getUTCHours", 0, get_utc_hours::<H>),
        ("getMinutes", 0, get_minutes::<H>),
        ("getUTCMinutes", 0, get_utc_minutes::<H>),
        ("getSeconds", 0, get_seconds::<H>),
        ("getUTCSeconds", 0, get_utc_seconds::<H>),
        ("getMilliseconds", 0, get_milliseconds::<H>),
        ("getUTCMilliseconds", 0, get_utc_milliseconds::<H>),
        ("getTimezoneOffset", 0, get_timezone_offset::<H>),
        ("getYear", 0, get_year::<H>),
        ("setTime", 1, set_time::<H>),
        ("setMilliseconds", 1, set_milliseconds::<H>),
        ("setUTCMilliseconds", 1, set_utc_milliseconds::<H>),
        ("setSeconds", 2, set_seconds::<H>),
        ("setUTCSeconds", 2, set_utc_seconds::<H>),
        ("setMinutes", 3, set_minutes::<H>),
        ("setUTCMinutes", 3, set_utc_minutes::<H>),
        ("setHours", 4, set_hours::<H>),
        ("setUTCHours", 4, set_utc_hours::<H>),
        ("setDate", 1, set_date::<H>),
        ("setUTCDate", 1, set_utc_date::<H>),
        ("setMonth", 2, set_month::<H>),
        ("setUTCMonth", 2, set_utc_month::<H>),
        ("setFullYear", 3, set_full_year::<H>),
        ("setUTCFullYear", 3, set_utc_full_year::<H>),
        ("setYear", 1, set_year::<H>),
        ("toISOString", 0, to_iso_string::<H>),
        ("toJSON", 1, to_json::<H>),
        ("toString", 0, to_string::<H>),
        ("toDateString", 0, to_date_string::<H>),
        ("toTimeString", 0, to_time_string::<H>),
        ("toUTCString", 0, to_utc_string::<H>),
        ("toLocaleString", 0, to_locale_string::<H>),
        ("toLocaleDateString", 0, to_locale_date_string::<H>),
        ("toLocaleTimeString", 0, to_locale_time_string::<H>),
    ];
    let mut utc_string_function = None;
    for &(name, length, handler) in methods {
        let function = install_function(
            heap,
            atoms,
            shapes,
            builtins,
            crate::intrinsics::BuiltinDef {
                name,
                length,
                handler,
            },
        );
        if name == "toUTCString" {
            utc_string_function = Some(function);
        }
        define_data(heap, atoms, shapes, prototype, name, function);
    }
    define_data(
        heap,
        atoms,
        shapes,
        prototype,
        "toGMTString",
        utc_string_function.expect("toUTCString is installed"),
    );
    let to_primitive = install_function(
        heap,
        atoms,
        shapes,
        builtins,
        crate::intrinsics::BuiltinDef {
            name: "[Symbol.toPrimitive]",
            length: 1,
            handler: date_to_primitive::<H>,
        },
    );
    super::define_symbol_property(
        heap,
        shapes,
        prototype,
        builtins.symbol_to_primitive(),
        Property::Data {
            value: to_primitive,
            writable: false,
            enumerable: false,
            configurable: true,
        },
    );
    globals.insert(EcmaString::encode("Date"), constructor);
}

/// `Date.prototype[@@toPrimitive]`: unlike every other object, a Date reads
/// the `default` hint as `string`.
fn date_to_primitive<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if !machine.is_object(this) {
        return Err(type_error(
            "Date.prototype[Symbol.toPrimitive] requires an object receiver",
        ));
    }
    let hint = args
        .first()
        .and_then(|value| machine.string_value(*value))
        .ok_or_else(|| type_error("Invalid Date.prototype[Symbol.toPrimitive] hint"))?;
    let prefer_string = if hint.eq_ascii("string") || hint.eq_ascii("default") {
        true
    } else if hint.eq_ascii("number") {
        false
    } else {
        return Err(type_error(
            "Invalid Date.prototype[Symbol.toPrimitive] hint",
        ));
    };
    Ok(BuiltinOutcome::Value(
        machine.ordinary_to_primitive(this, prefer_string)?,
    ))
}

fn named(atoms: &mut crate::AtomTable, name: &str) -> PropertyKey {
    PropertyKey::Named(atoms.intern_str(name))
}
fn builtin_property(value: Value) -> Property {
    Property::Data {
        value,
        writable: true,
        enumerable: false,
        configurable: true,
    }
}
fn native_properties(heap: &mut Heap, object: Value) -> &mut PropertyMap {
    let Some(bamts_native::Decoded::HeapRef(id)) = object.decode() else {
        panic!("native function reference")
    };
    let HeapEntry::NativeFunction { properties, .. } = &mut heap[id.slot() as usize - 1] else {
        panic!("native function")
    };
    properties
}
fn result(value: f64) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(crate::number_value(value)))
}
fn string_result<H: Host>(
    machine: &mut Machine<'_, H>,
    text: String,
) -> Result<BuiltinOutcome, EvalFailure> {
    Ok(BuiltinOutcome::Value(allocate_string(
        machine,
        EcmaString::encode(&text),
    )?))
}
fn timezone<H: Host>(machine: &Machine<'_, H>) -> Result<TimeZoneRule, EvalFailure> {
    TimeZoneRule::from_host(machine.host).map_err(|_| type_error("unsupported host timezone"))
}
fn date_time<H: Host>(machine: &Machine<'_, H>, this: Value) -> Result<f64, EvalFailure> {
    let Some(index) = machine.runtime_slot(this).map_err(EvalFailure::Runtime)? else {
        return Err(type_error("Date method called on incompatible receiver"));
    };
    let HeapEntry::Date { time, .. } = &machine.heap[index] else {
        return Err(type_error("Date method called on incompatible receiver"));
    };
    Ok(*time)
}
fn write_date_time<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    time: f64,
) -> Result<BuiltinOutcome, EvalFailure> {
    let Some(index) = machine.runtime_slot(this).map_err(EvalFailure::Runtime)? else {
        return Err(type_error("Date method called on incompatible receiver"));
    };
    let HeapEntry::Date { time: slot, .. } = &mut machine.heap[index] else {
        return Err(type_error("Date method called on incompatible receiver"));
    };
    *slot = time;
    result(time)
}
fn numbers<H: Host>(machine: &mut Machine<'_, H>, args: &[Value]) -> Result<Vec<f64>, EvalFailure> {
    args.iter()
        .map(|&value| machine.coerce_number_observable(value).map(value_number))
        .collect()
}

fn constructor<H: Host>(
    machine: &mut Machine<'_, H>,
    _this: Value,
    args: &[Value],
    constructing: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    if !constructing {
        let now = time_clip(machine.host.now_ms() as f64);
        return string_result(
            machine,
            date_string(now, &timezone(machine)?, DateStringKind::Full),
        );
    }
    let milliseconds = if args.is_empty() {
        time_clip(machine.host.now_ms() as f64)
    } else if args.len() == 1 {
        let value = args[0];
        let copied = machine
            .runtime_slot(value)
            .map_err(EvalFailure::Runtime)?
            .and_then(|index| match machine.heap[index] {
                HeapEntry::Date { time, .. } => Some(time),
                _ => None,
            });
        if let Some(time) = copied {
            time
        } else {
            let primitive = machine.coerce_primitive_default(value)?;
            if let Some(text) = machine.string_value(primitive) {
                let text = text.to_utf8_lossy();
                let zone = if date_text_uses_local_zone(&text) {
                    timezone(machine)?
                } else {
                    TimeZoneRule::utc()
                };
                parse_date_text(&text, &zone).unwrap_or(f64::NAN)
            } else {
                time_clip(value_number(machine.coerce_number_observable(primitive)?))
            }
        }
    } else {
        let values = numbers(machine, &args[..args.len().min(7)])?;
        components_to_time(&values, &timezone(machine)?, true)
    };
    let default_prototype = machine.intrinsics.builtins.date_prototype();
    let prototype = super::prototype_from_new_target(machine, default_prototype)?;
    let object = machine
        .allocate(HeapEntry::Date {
            time: milliseconds,
            properties: PropertyMap::default(),
            prototype: Some(prototype),
            extensible: true,
        })
        .map_err(EvalFailure::Runtime)?;
    Ok(BuiltinOutcome::Value(object))
}
fn now<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    result(time_clip(machine.host.now_ms() as f64))
}
fn parse<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let text =
        machine.coerce_string_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?;
    let text = text.to_utf8_lossy();
    let zone = if date_text_uses_local_zone(&text) {
        timezone(machine)?
    } else {
        TimeZoneRule::utc()
    };
    result(parse_date_text(&text, &zone).unwrap_or(f64::NAN))
}
fn utc<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let values = numbers(machine, &args[..args.len().min(7)])?;
    if args.is_empty() {
        return result(f64::NAN);
    }
    result(components_to_time(&values, &TimeZoneRule::utc(), false))
}
fn components_to_time(values: &[f64], zone: &TimeZoneRule, local: bool) -> f64 {
    let mut c = [0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0];
    for (target, source) in c.iter_mut().zip(values) {
        *target = *source;
    }
    if !c.iter().all(|v| v.is_finite()) {
        return f64::NAN;
    }
    let year = to_integer(c[0]);
    c[0] = if (0.0..=99.0).contains(&year) {
        year + 1900.0
    } else {
        year
    };
    let made = make_date(
        make_day(c[0], c[1], c[2]),
        make_time(c[3], c[4], c[5], c[6]),
    );
    time_clip(if local { zone.utc_time(made) } else { made })
}

macro_rules! getter {
    ($name:ident, $local:expr, $extract:expr) => {
        fn $name<H: Host>(
            machine: &mut Machine<'_, H>,
            this: Value,
            _: &[Value],
            _: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            let mut time = date_time(machine, this)?;
            if time.is_nan() {
                return result(f64::NAN);
            }
            if $local {
                time = timezone(machine)?.local_time(time);
            }
            result(($extract)(time) as f64)
        }
    };
}
getter!(get_full_year, true, year_from_time);
getter!(get_utc_full_year, false, year_from_time);
getter!(get_month, true, month_from_time);
getter!(get_utc_month, false, month_from_time);
getter!(get_date, true, date_from_time);
getter!(get_utc_date, false, date_from_time);
getter!(get_day, true, week_day);
getter!(get_utc_day, false, week_day);
getter!(get_hours, true, hour_from_time);
getter!(get_utc_hours, false, hour_from_time);
getter!(get_minutes, true, min_from_time);
getter!(get_utc_minutes, false, min_from_time);
getter!(get_seconds, true, sec_from_time);
getter!(get_utc_seconds, false, sec_from_time);
getter!(get_milliseconds, true, ms_from_time);
getter!(get_utc_milliseconds, false, ms_from_time);
fn get_time<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    result(date_time(machine, this)?)
}
fn get_timezone_offset<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    if time.is_nan() {
        result(f64::NAN)
    } else {
        result(-f64::from(timezone(machine)?.offset_at_utc(time)) / 60.0)
    }
}
fn get_year<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    if time.is_nan() {
        result(f64::NAN)
    } else {
        result((year_from_time(timezone(machine)?.local_time(time)) - 1900) as f64)
    }
}

fn set_time<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    date_time(machine, this)?;
    let value = numbers(machine, &args[..args.len().min(1)])?
        .first()
        .copied()
        .unwrap_or(f64::NAN);
    write_date_time(machine, this, time_clip(value))
}
fn set_time_fields<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    local: bool,
    first: usize,
) -> Result<BuiltinOutcome, EvalFailure> {
    let raw = date_time(machine, this)?;
    let mut supplied = numbers(machine, &args[..args.len().min(4 - first)])?;
    if supplied.is_empty() {
        supplied.push(f64::NAN);
    }
    if raw.is_nan() {
        return Ok(BuiltinOutcome::Value(Value::number(f64::NAN)));
    }
    let zone = if local {
        Some(timezone(machine)?)
    } else {
        None
    };
    let base = zone.as_ref().map_or(raw, |zone| zone.local_time(raw));
    let mut fields = [
        hour_from_time(base) as f64,
        min_from_time(base) as f64,
        sec_from_time(base) as f64,
        ms_from_time(base) as f64,
    ];
    for (target, value) in fields[first..].iter_mut().zip(supplied) {
        *target = value;
    }
    let made = make_date(
        day(base),
        make_time(fields[0], fields[1], fields[2], fields[3]),
    );
    let utc = zone.as_ref().map_or(made, |zone| zone.utc_time(made));
    write_date_time(machine, this, time_clip(utc))
}
fn set_calendar_fields<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    local: bool,
    first: usize,
    invalid_zero: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let raw = date_time(machine, this)?;
    let mut supplied = numbers(machine, &args[..args.len().min(3 - first)])?;
    if supplied.is_empty() {
        supplied.push(f64::NAN);
    }
    if raw.is_nan() && !invalid_zero {
        return Ok(BuiltinOutcome::Value(Value::number(f64::NAN)));
    }
    let zone = if local {
        Some(timezone(machine)?)
    } else {
        None
    };
    let base = if raw.is_nan() && invalid_zero {
        0.0
    } else {
        zone.as_ref().map_or(raw, |zone| zone.local_time(raw))
    };
    let mut fields = [
        year_from_time(base) as f64,
        month_from_time(base) as f64,
        date_from_time(base) as f64,
    ];
    for (target, value) in fields[first..].iter_mut().zip(supplied) {
        *target = value;
    }
    let made = make_date(
        make_day(fields[0], fields[1], fields[2]),
        time_within_day(base),
    );
    let utc = zone.as_ref().map_or(made, |zone| zone.utc_time(made));
    write_date_time(machine, this, time_clip(utc))
}
macro_rules! time_setter {
    ($name:ident, $local:expr, $first:expr) => {
        fn $name<H: Host>(
            m: &mut Machine<'_, H>,
            t: Value,
            a: &[Value],
            _: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            set_time_fields(m, t, a, $local, $first)
        }
    };
}
time_setter!(set_milliseconds, true, 3);
time_setter!(set_utc_milliseconds, false, 3);
time_setter!(set_seconds, true, 2);
time_setter!(set_utc_seconds, false, 2);
time_setter!(set_minutes, true, 1);
time_setter!(set_utc_minutes, false, 1);
time_setter!(set_hours, true, 0);
time_setter!(set_utc_hours, false, 0);
macro_rules! calendar_setter {
    ($name:ident, $local:expr, $first:expr, $zero:expr) => {
        fn $name<H: Host>(
            m: &mut Machine<'_, H>,
            t: Value,
            a: &[Value],
            _: bool,
        ) -> Result<BuiltinOutcome, EvalFailure> {
            set_calendar_fields(m, t, a, $local, $first, $zero)
        }
    };
}
calendar_setter!(set_date, true, 2, false);
calendar_setter!(set_utc_date, false, 2, false);
calendar_setter!(set_month, true, 1, false);
calendar_setter!(set_utc_month, false, 1, false);
calendar_setter!(set_full_year, true, 0, true);
calendar_setter!(set_utc_full_year, false, 0, true);
fn set_year<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    date_time(machine, this)?;
    let mut value = numbers(machine, &args[..args.len().min(1)])?
        .first()
        .copied()
        .unwrap_or(f64::NAN);
    if value.is_nan() {
        return write_date_time(machine, this, f64::NAN);
    }
    value = to_integer(value);
    if (0.0..=99.0).contains(&value) {
        value += 1900.0;
    }
    set_calendar_fields(machine, this, &[crate::number_value(value)], true, 0, true)
}

fn to_iso_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let text =
        iso_string(date_time(machine, this)?).ok_or_else(|| range_error("Invalid time value"))?;
    string_result(machine, text)
}
fn to_json<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let primitive = machine.coerce_primitive_observable(this, false)?;
    if matches!(primitive.decode(), Some(bamts_native::Decoded::Number(value)) if !value.is_finite())
    {
        return Ok(BuiltinOutcome::Value(Value::NULL));
    }
    let method = machine.get_named_property(this, "toISOString")?;
    if !machine.is_callable(method)? {
        return Err(type_error("toISOString is not callable"));
    }
    Ok(BuiltinOutcome::Value(machine.call_value(
        method,
        this,
        &[],
    )?))
}
#[derive(Clone, Copy)]
enum DateStringKind {
    Full,
    Date,
    Time,
}
/// The shared body of the three `toLocale*` methods. ECMA-402 gives each a
/// component requirement and defaults of its own.
fn locale_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    required: RequiredComponents,
    defaults: DefaultComponents,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    let locales = args.first().copied().unwrap_or(Value::UNDEFINED);
    let options = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    super::intl::date_to_locale_string(machine, time, locales, options, required, defaults)
}
fn to_locale_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    locale_string(
        machine,
        this,
        args,
        RequiredComponents::Any,
        DefaultComponents::All,
    )
}
fn to_locale_date_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    locale_string(
        machine,
        this,
        args,
        RequiredComponents::Date,
        DefaultComponents::Date,
    )
}
fn to_locale_time_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    locale_string(
        machine,
        this,
        args,
        RequiredComponents::Time,
        DefaultComponents::Time,
    )
}
fn to_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    if !time.is_finite() {
        return string_result(machine, "Invalid Date".to_owned());
    }
    let zone = timezone(machine)?;
    string_result(machine, date_string(time, &zone, DateStringKind::Full))
}
fn to_date_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    if !time.is_finite() {
        return string_result(machine, "Invalid Date".to_owned());
    }
    let zone = timezone(machine)?;
    string_result(machine, date_string(time, &zone, DateStringKind::Date))
}
fn to_time_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    if !time.is_finite() {
        return string_result(machine, "Invalid Date".to_owned());
    }
    let zone = timezone(machine)?;
    string_result(machine, date_string(time, &zone, DateStringKind::Time))
}
fn to_utc_string<H: Host>(
    machine: &mut Machine<'_, H>,
    this: Value,
    _: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let time = date_time(machine, this)?;
    let text = if time.is_nan() {
        "Invalid Date".to_owned()
    } else {
        utc_string(time)
    };
    string_result(machine, text)
}

const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];
fn iso_string(time: f64) -> Option<String> {
    if !time.is_finite() || time.abs() > MAX_TIME_VALUE {
        return None;
    }
    let year = year_from_time(time);
    let year_text = if (0..=9999).contains(&year) {
        format!("{year:04}")
    } else if year < 0 {
        format!("-{:06}", year.unsigned_abs())
    } else {
        format!("+{year:06}")
    };
    Some(format!(
        "{year_text}-{:02}-{:02}T{:02}:{:02}:{:02}.{:03}Z",
        month_from_time(time) + 1,
        date_from_time(time),
        hour_from_time(time),
        min_from_time(time),
        sec_from_time(time),
        ms_from_time(time)
    ))
}
/// At least four digits, after a `-` for a negative year.
fn year_string(year: impl Into<i64>) -> String {
    let year = year.into();
    let sign = if year < 0 { "-" } else { "" };
    format!("{sign}{:04}", year.unsigned_abs())
}
fn utc_string(time: f64) -> String {
    format!(
        "{}, {:02} {} {} {:02}:{:02}:{:02} GMT",
        WEEKDAYS[week_day(time) as usize],
        date_from_time(time),
        MONTHS[month_from_time(time) as usize],
        year_string(year_from_time(time)),
        hour_from_time(time),
        min_from_time(time),
        sec_from_time(time)
    )
}
fn date_string(time: f64, zone: &TimeZoneRule, kind: DateStringKind) -> String {
    if !time.is_finite() {
        return "Invalid Date".to_owned();
    }
    let local = zone.local_time(time);
    let date = format!(
        "{} {} {:02} {}",
        WEEKDAYS[week_day(local) as usize],
        MONTHS[month_from_time(local) as usize],
        date_from_time(local),
        year_string(year_from_time(local))
    );
    let offset = zone.offset_at_utc(time);
    let sign = if offset < 0 { '-' } else { '+' };
    let absolute = offset.unsigned_abs();
    let clock = format!(
        "{:02}:{:02}:{:02} GMT{sign}{:02}{:02} ({})",
        hour_from_time(local),
        min_from_time(local),
        sec_from_time(local),
        absolute / 3_600,
        absolute % 3_600 / 60,
        zone.name_at_utc(time)
    );
    match kind {
        DateStringKind::Full => format!("{date} {clock}"),
        DateStringKind::Date => date,
        DateStringKind::Time => clock,
    }
}

fn date_text_uses_local_zone(text: &str) -> bool {
    if text.contains('/') {
        return true;
    }
    let Some(time_separator) = text.find('T') else {
        return false;
    };
    let time = &text[time_separator + 1..];
    !time.ends_with('Z')
        && time
            .len()
            .checked_sub(6)
            .and_then(|start| parse_iso_offset(&time[start..]))
            .is_none()
}

fn parse_date_text(text: &str, zone: &TimeZoneRule) -> Option<f64> {
    parse_iso(text, zone)
        .or_else(|| parse_utc_output(text))
        .or_else(|| parse_local_output(text, zone))
        .or_else(|| parse_legacy_slash(text, zone))
}
fn parse_iso(text: &str, zone: &TimeZoneRule) -> Option<f64> {
    let bytes = text.as_bytes();
    let (year, mut cursor) = if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
        let sign = if bytes[0] == b'-' { -1 } else { 1 };
        (sign * text.get(1..7)?.parse::<i64>().ok()?, 7)
    } else {
        (text.get(0..4)?.parse().ok()?, 4)
    };
    if text.get(0..7) == Some("-000000") {
        return None;
    }
    let mut month = 1i64;
    let mut date = 1i64;
    if cursor < text.len() {
        if bytes.get(cursor) != Some(&b'-') {
            return None;
        }
        month = text.get(cursor + 1..cursor + 3)?.parse().ok()?;
        cursor += 3;
        if cursor < text.len() && bytes.get(cursor) == Some(&b'-') {
            date = text.get(cursor + 1..cursor + 3)?.parse().ok()?;
            cursor += 3;
        }
    }
    if !(1..=12).contains(&month) || !(1..=days_in_month(year, month)).contains(&date) {
        return None;
    }
    let date_ms = make_date(make_day(year as f64, (month - 1) as f64, date as f64), 0.0);
    if cursor == text.len() {
        return Some(time_clip(date_ms));
    }
    if bytes.get(cursor) != Some(&b'T') {
        return None;
    }
    cursor += 1;
    let hour: i64 = text.get(cursor..cursor + 2)?.parse().ok()?;
    cursor += 2;
    if bytes.get(cursor) != Some(&b':') {
        return None;
    }
    cursor += 1;
    let minute: i64 = text.get(cursor..cursor + 2)?.parse().ok()?;
    cursor += 2;
    let mut second = 0i64;
    let mut millisecond = 0i64;
    if bytes.get(cursor) == Some(&b':') {
        cursor += 1;
        second = text.get(cursor..cursor + 2)?.parse().ok()?;
        cursor += 2;
    }
    if bytes.get(cursor) == Some(&b'.') {
        cursor += 1;
        let start = cursor;
        while bytes.get(cursor).is_some_and(u8::is_ascii_digit) {
            cursor += 1;
        }
        if cursor == start {
            return None;
        }
        let fraction = &text[start..cursor];
        let first_three = &fraction[..fraction.len().min(3)];
        millisecond = first_three.parse::<i64>().ok()? * 10_i64.pow((3 - first_three.len()) as u32);
    }
    if minute > 59
        || second > 59
        || hour > 24
        || (hour == 24 && (minute != 0 || second != 0 || millisecond != 0))
    {
        return None;
    }
    let local = make_date(
        day(date_ms),
        make_time(
            hour as f64,
            minute as f64,
            second as f64,
            millisecond as f64,
        ),
    );
    let utc = if cursor == text.len() {
        zone.utc_time(local)
    } else if &text[cursor..] == "Z" {
        local
    } else {
        local - f64::from(parse_iso_offset(&text[cursor..])?) * MS_PER_SECOND
    };
    Some(time_clip(utc))
}
fn parse_utc_output(text: &str) -> Option<f64> {
    let (_, rest) = text.split_once(", ")?;
    let parts: Vec<_> = rest.split_whitespace().collect();
    if parts.len() != 5 || parts[4] != "GMT" {
        return None;
    }

    let date: i64 = parts[0].parse().ok()?;
    let month = MONTHS.iter().position(|&m| m == parts[1])? as i64;
    let year: i64 = parts[2].parse().ok()?;
    let clock: Vec<_> = parts[3].split(':').collect();
    if clock.len() != 3 {
        return None;
    }
    Some(time_clip(make_date(
        make_day(year as f64, month as f64, date as f64),
        make_time(
            clock[0].parse().ok()?,
            clock[1].parse().ok()?,
            clock[2].parse().ok()?,
            0.0,
        ),
    )))
}
fn parse_legacy_slash(text: &str, zone: &TimeZoneRule) -> Option<f64> {
    let mut fields = text.split('/');
    let month: i64 = fields.next()?.parse().ok()?;
    let date: i64 = fields.next()?.parse().ok()?;
    let mut year: i64 = fields.next()?.parse().ok()?;
    if fields.next().is_some() || !(1..=12).contains(&month) {
        return None;
    }
    if (0..=99).contains(&year) {
        year += if year <= 49 { 2000 } else { 1900 };
    }
    if !(1..=days_in_month(year, month)).contains(&date) {
        return None;
    }
    Some(time_clip(zone.utc_time(make_date(
        make_day(year as f64, (month - 1) as f64, date as f64),
        0.0,
    ))))
}
fn parse_local_output(text: &str, zone: &TimeZoneRule) -> Option<f64> {
    let parts: Vec<_> = text.split_whitespace().collect();
    if parts.len() < 6 || !parts[5].starts_with("GMT") {
        return None;
    }
    let month = MONTHS.iter().position(|&m| m == parts[1])? as i64;
    let date: f64 = parts[2].parse().ok()?;
    let year: f64 = parts[3].parse().ok()?;
    let clock: Vec<_> = parts[4].split(':').collect();
    if clock.len() != 3 {
        return None;
    }
    let local = make_date(
        make_day(year, month as f64, date),
        make_time(
            clock[0].parse().ok()?,
            clock[1].parse().ok()?,
            clock[2].parse().ok()?,
            0.0,
        ),
    );
    let offset_text = &parts[5][3..];
    let offset = if offset_text.len() == 5 {
        let with_colon = format!("{}:{}", &offset_text[..3], &offset_text[3..]);
        parse_iso_offset(&with_colon)?
    } else {
        return Some(time_clip(zone.utc_time(local)));
    };
    Some(time_clip(local - f64::from(offset) * MS_PER_SECOND))
}

#[cfg(test)]
mod to_primitive_tests {
    use super::super::test_support::{TestHost, blank_program, ordinary_object};
    use super::*;
    use crate::{Limits, ThrowOrigin};

    fn hint(machine: &mut Machine<'_, TestHost>, text: &str) -> Value {
        machine
            .allocate(HeapEntry::String(EcmaString::encode(text)))
            .unwrap()
    }

    #[test]
    fn to_primitive_reads_each_hint_and_rejects_the_rest() {
        let module = blank_program("<test>");
        let mut host = TestHost;
        let mut machine = Machine::new(&module, &mut host, Limits::default());
        let date_constructor = machine.intrinsics.global("Date").unwrap();
        let prototype = machine
            .get_named_property(date_constructor, "prototype")
            .unwrap();
        let key = machine
            .property_key_from_value(machine.intrinsics.builtins.symbol_to_primitive())
            .unwrap();
        let method = machine.get_property_key(prototype, &key).unwrap();

        let object = ordinary_object(&mut machine);
        let to_string = hint(&mut machine, "from toString");
        let to_string_fn = machine
            .get_named_property(machine.intrinsics.object_prototype, "valueOf")
            .unwrap();
        machine
            .set_data_property(object, "toString", to_string_fn)
            .unwrap();
        machine.set_data_property(object, "tag", to_string).unwrap();

        for valid in ["string", "default", "number"] {
            let argument = hint(&mut machine, valid);
            assert!(matches!(
                machine.call_value(method, object, &[argument]),
                Err(EvalFailure::Throw(ThrowOrigin::TypeError { .. }))
            ));
        }
        for invalid in [hint(&mut machine, "bogus"), Value::UNDEFINED] {
            let failure = machine.call_value(method, object, &[invalid]);
            assert!(matches!(
                failure,
                Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                    operation: "Invalid Date.prototype[Symbol.toPrimitive] hint"
                }))
            ));
        }
        let number_hint = hint(&mut machine, "number");
        assert!(matches!(
            machine.call_value(method, Value::int32(1), &[number_hint]),
            Err(EvalFailure::Throw(ThrowOrigin::TypeError {
                operation: "Date.prototype[Symbol.toPrimitive] requires an object receiver"
            }))
        ));
    }
}

#[cfg(test)]
mod tests;
