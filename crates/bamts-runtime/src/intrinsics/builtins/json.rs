//! Complete `JSON` namespace semantics for the C8.1 gate.
//!
//! This module owns the edge-closing behavior of the C8.1 gate:
//!
//! - `JSON.parse` rebuilt on CreateDataProperty semantics: parsed objects and
//!   reviver write-backs define own properties instead of assigning, so
//!   prototype setters cannot observe or redirect JSON materialization.
//! - Reviver source-text access (tc39 proposal-json-parse-with-source, shipped
//!   in V8 12.4 / Firefox 144): the reviver receives a third `context`
//!   argument whose own `source` property carries the exact source slice of
//!   each unmodified primitive.
//! - `JSON.rawJSON` / `JSON.isRawJSON`. Written tests pin the brand check on a
//!   private-name marker no script-side object can forge: the brand is a
//!   `PropertyKey::Private` slot created at install time, stored only on the
//!   `JSON` namespace and on genuine raw-JSON objects; private names are
//!   invisible to every own-key reflection path from script.
//! - `JSON.stringify` with spec-ordered coercion (replacer before space),
//!   Number/String wrapper unwrapping for `space`, `toJSON` before the
//!   replacer, BigInt rejection, cycle detection, hole/undefined/function
//!   null-mapping, gap truncation, and lone-surrogate escaping.
//! - [`evaluate_json_module_source`], the machine-side helper for JSON module
//!   loading: it parses module source text into the fresh JSON tree that the
//!   default export of a JSON module namespace binds.

use crate::heap::Heap;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use bamts_bytecode::{EcmaString, EcmaStringBuilder};
use bamts_native::{Decoded, Value};

use super::{
    allocate_array, allocate_string, define_data, install_function, length_of_array_like,
    type_error,
};
use crate::intrinsics::{BuiltinOutcome, BuiltinTable};
use crate::{EvalFailure, HeapEntry, Host, Machine, Property, PropertyKey, PropertyMap};

/// The JSON nesting where a machine that does not measure its native stack stops, as
/// in a test or an embedded script on a thread of unknown size. Each level is one
/// Rust frame, so this stays far below a small stack.
const UNMEASURED_JSON_DEPTH: usize = 256;

/// `space` never contributes more than ten indentation units (ECMA-262
/// clamp), and string gaps truncate to their first ten code units.
const MAX_GAP_UNITS: usize = 10;

/// Whether one more level of a recursive JSON walk, `JSON.stringify` or a reviver,
/// passes the stack. A machine that measures its native stack stops only where that
/// stack is full, so both go at least as deep as in V8. The parser does not recurse.
fn json_nesting_overflows<H: Host>(machine: &Machine<'_, H>, depth: usize) -> bool {
    if machine.limits.max_stack_bytes == usize::MAX {
        depth >= UNMEASURED_JSON_DEPTH
    } else {
        machine.native_stack_overflows()
    }
}

/// The `RangeError` of a call that passes the stack, which the program can catch.
fn json_depth_error() -> EvalFailure {
    EvalFailure::Throw(crate::STACK_OVERFLOW)
}

fn syntax_error<H: Host>(machine: &mut Machine<'_, H>, message: String) -> EvalFailure {
    let id = machine
        .intrinsics
        .builtins
        .id_named("SyntaxError")
        .expect("SyntaxError installed");
    machine.throw_error(id, EcmaString::encode(&message))
}

/// Creates and installs the complete `JSON` namespace.
///
/// The namespace has one owner: this installer registers the standard methods,
/// anchors the raw-JSON brand, applies `@@toStringTag`, and publishes the
/// global only after the object is complete.
pub(super) fn install<H: Host>(
    heap: &mut Heap,
    atoms: &mut crate::AtomTable,
    shapes: &mut crate::ShapeTable,
    globals: &mut BTreeMap<EcmaString, Value>,
    builtins: &mut BuiltinTable<H>,
) {
    let json = super::push(
        heap,
        HeapEntry::Object {
            properties: PropertyMap::default(),
            prototype: Some(builtins.object_prototype()),
            extensible: true,
            boxed_primitive: None,
        },
    );
    for (name, length, handler) in [
        (
            "parse",
            2,
            parse::<H> as crate::intrinsics::BuiltinHandler<H>,
        ),
        ("stringify", 3, stringify::<H>),
        ("rawJSON", 1, raw_json::<H>),
        ("isRawJSON", 1, is_raw_json::<H>),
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
        define_data(heap, atoms, shapes, json, name, function);
    }
    let brand_index = heap.len() as u32;
    let brand = super::push(
        heap,
        HeapEntry::PrivateName {
            description: EcmaString::encode("%JSON.rawJSON%"),
        },
    );
    let json_index = super::heap_index(json);
    let HeapEntry::Object { properties, .. } = &mut heap[json_index] else {
        panic!("JSON builtin installs a namespace object")
    };
    properties.insert(
        shapes,
        PropertyKey::Private(brand_index),
        Property::Data {
            value: brand,
            writable: false,
            enumerable: false,
            configurable: false,
        },
    );
    super::define_to_string_tag(heap, shapes, json, builtins.symbol_to_string_tag(), "JSON");
    globals.insert(EcmaString::encode("JSON"), json);
}

/// The slot of the raw-JSON brand private name and its heap value, recovered
/// from the `JSON` namespace on every use. Private-name keys never appear in
/// any script-visible key enumeration, so reviver and serializer code can
/// safely trust a presence check as a true internal slot.
fn raw_json_brand<H: Host>(machine: &Machine<'_, H>) -> Option<(u32, Value)> {
    let json = machine.intrinsics.global("JSON")?;
    let json_index = super::heap_index(json);
    let HeapEntry::Object { properties, .. } = &machine.heap[json_index] else {
        return None;
    };
    properties
        .iter(&machine.shapes)
        .find_map(|(key, property)| {
            if let (PropertyKey::Private(slot), Property::Data { value, .. }) = (key, property) {
                Some((*slot, *value))
            } else {
                None
            }
        })
}

fn has_raw_json_brand<H: Host>(machine: &mut Machine<'_, H>, value: Value) -> bool {
    let Some((brand_slot, _)) = raw_json_brand(machine) else {
        return false;
    };
    let Ok(Some(index)) = machine.runtime_slot(value) else {
        return false;
    };
    // The brand alone is necessary but not sufficient: the JSON namespace
    // itself anchors the brand, so also require the frozen null-prototype
    // shape with an own `rawJSON` string. Scripts can satisfy the shape but
    // never the private key, so the conjunction is still unforgeable.
    let (branded, text_value) = match &machine.heap[index] {
        HeapEntry::Object {
            properties,
            prototype: None,
            extensible: false,
            ..
        } => (
            properties.contains_key(&machine.shapes, &PropertyKey::Private(brand_slot)),
            match properties.get_ascii(&machine.shapes, &machine.atoms, "rawJSON") {
                Some(Property::Data {
                    value,
                    writable: false,
                    configurable: false,
                    ..
                }) => Some(*value),
                _ => None,
            },
        ),
        _ => (false, None),
    };
    branded && text_value.is_some_and(|text| machine.string_value(text).is_some())
}

/// The verbatim text of a genuine raw-JSON object, without quoting.
fn raw_json_text<H: Host>(machine: &mut Machine<'_, H>, value: Value) -> Option<EcmaString> {
    if !has_raw_json_brand(machine, value) {
        return None;
    }
    let index = machine.runtime_slot(value).ok()??;
    let text_value = match &machine.heap[index] {
        HeapEntry::Object { properties, .. } => {
            match properties.get_ascii(&machine.shapes, &machine.atoms, "rawJSON") {
                Some(Property::Data { value, .. }) => Some(*value),
                _ => None,
            }
        }
        _ => None,
    }?;
    machine.string_value(text_value)
}

/// CreateDataPropertyOrThrow semantics: defines an own data property on the
/// target without consulting the prototype chain, so a setter installed on
/// `Object.prototype` or `Array.prototype` cannot observe JSON writes.
fn create_data_property<H: Host>(
    machine: &mut Machine<'_, H>,
    object: Value,
    key: PropertyKey,
    value: Value,
) -> Result<(), EvalFailure> {
    machine.create_data_property_key(object, key, value)
}

// ---- JSON.rawJSON / JSON.isRawJSON ----------------------------------------

fn raw_json_error<H: Host>(machine: &mut Machine<'_, H>, message: &str) -> EvalFailure {
    syntax_error(
        machine,
        format!("JSON.rawJSON rejected its input: {message}"),
    )
}

fn raw_json<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let text =
        machine.coerce_string_observable(args.first().copied().unwrap_or(Value::UNDEFINED))?;
    let units = text.as_units();
    if units.is_empty()
        || matches!(units[0], 0x09 | 0x0A | 0x0D | 0x20)
        || matches!(units[units.len() - 1], 0x09 | 0x0A | 0x0D | 0x20)
    {
        return Err(raw_json_error(
            machine,
            "empty or whitespace-padded text is not valid raw JSON",
        ));
    }
    match parse_root(machine, &text)? {
        JsonNode::Primitive { .. } => {}
        JsonNode::Array { .. } | JsonNode::Object { .. } => {
            return Err(raw_json_error(
                machine,
                "objects and arrays are not valid raw JSON values",
            ));
        }
    }
    let (brand_slot, brand) =
        raw_json_brand(machine).expect("json::install runs before any handler");
    let text_value = allocate_string(machine, text)?;
    let raw_json_key = PropertyKey::Named(machine.intern_str("rawJSON"));
    let mut properties = PropertyMap::default();
    properties.insert(
        &mut machine.shapes,
        raw_json_key,
        Property::Data {
            value: text_value,
            writable: false,
            enumerable: true,
            configurable: false,
        },
    );
    properties.insert(
        &mut machine.shapes,
        PropertyKey::Private(brand_slot),
        Property::Data {
            value: brand,
            writable: false,
            enumerable: false,
            configurable: false,
        },
    );
    let object = machine
        .allocate(HeapEntry::Object {
            properties,
            prototype: None,
            extensible: false,
            boxed_primitive: None,
        })
        .map_err(EvalFailure::Runtime)?;
    Ok(BuiltinOutcome::Value(object))
}

fn is_raw_json<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value = args.first().copied().unwrap_or(Value::UNDEFINED);
    Ok(BuiltinOutcome::Value(Value::boolean(has_raw_json_brand(
        machine, value,
    ))))
}

// ---- JSON.parse -----------------------------------------------------------

fn parse<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let text_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let reviver_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let (source, root) = machine.with_native_roots(&[text_arg, reviver_arg], |machine| {
        let source = machine.to_string(text_arg)?;
        let root = parse_root(machine, &source)?;
        Ok::<_, EvalFailure>((source, root))
    })?;
    // The reviver is only classified after the text parses, matching
    // evaluation order: a SyntaxError in the input preempts reviver handling.
    let reviver = match args.get(1).copied() {
        Some(value) if machine.is_callable(value)? => Some(value),
        _ => None,
    };
    let root_value = root.value();
    let Some(reviver) = reviver else {
        return Ok(BuiltinOutcome::Value(root_value));
    };
    let mut parse_roots = vec![root_value, reviver];
    root.collect_heap_roots(&mut parse_roots);
    let wrapper = machine.with_native_roots(&parse_roots, |machine| {
        let wrapper = machine
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.object_prototype),
                extensible: true,
                boxed_primitive: None,
            })
            .map_err(EvalFailure::Runtime)?;
        let root_atom = PropertyKey::Named(machine.intern(EcmaString::default()));
        machine.with_native_roots(&[wrapper], |machine| {
            create_data_property(machine, wrapper, root_atom, root_value)
        })?;
        Ok::<_, EvalFailure>(wrapper)
    })?;
    parse_roots.push(wrapper);
    let result = machine.with_native_roots(&parse_roots, |machine| {
        walk_reviver(
            machine,
            wrapper,
            EcmaString::default(),
            Some(&root),
            reviver,
            source.as_units(),
            0,
        )
    })?;
    Ok(BuiltinOutcome::Value(result))
}

/// Parses a complete JSON document, converting grammar failures into abrupt
/// `SyntaxError` completions while preserving runtime failures untouched.
fn parse_root<H: Host>(
    machine: &mut Machine<'_, H>,
    source: &EcmaString,
) -> Result<JsonNode, EvalFailure> {
    let mut parser = Parser::new(source.as_units());
    (|| -> ParseResult<JsonNode> {
        parser.ws();
        let root = parser.value(machine)?;
        parser.ws();
        if parser.pos != parser.source.len() {
            return Err(ParseFailure::Syntax(parser.error_unexpected()));
        }
        Ok(root)
    })()
    .map_err(|failure| parse_failure(machine, failure))
}

fn parse_failure<H: Host>(machine: &mut Machine<'_, H>, failure: ParseFailure) -> EvalFailure {
    match failure {
        ParseFailure::Runtime(error) => error,
        ParseFailure::Syntax(message) => syntax_error(machine, message),
    }
}

/// A parse-created subtree plus the data the reviver walk needs: the built
/// value, and for primitives the exact span of source that produced it.
enum JsonNode {
    Primitive {
        value: Value,
        source: (usize, usize),
    },
    Array {
        value: Value,
        children: Vec<JsonNode>,
    },
    Object {
        value: Value,
        children: Vec<(EcmaString, JsonNode)>,
    },
}

impl JsonNode {
    fn value(&self) -> Value {
        match self {
            JsonNode::Primitive { value, .. }
            | JsonNode::Array { value, .. }
            | JsonNode::Object { value, .. } => *value,
        }
    }

    fn primitive_source(&self) -> Option<(usize, usize)> {
        match self {
            JsonNode::Primitive { source, .. } => Some(*source),
            _ => None,
        }
    }

    fn collect_heap_roots(&self, roots: &mut Vec<Value>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            let value = node.value();
            if matches!(value.decode(), Some(Decoded::HeapRef(_))) {
                roots.push(value);
            }
            match node {
                JsonNode::Primitive { .. } => {}
                JsonNode::Array { children, .. } => {
                    stack.extend(children.iter());
                }
                JsonNode::Object { children, .. } => {
                    stack.extend(children.iter().map(|(_, child)| child));
                }
            }
        }
    }

    /// Moves the children of this node into `pending`.
    fn release_children(&mut self, pending: &mut Vec<JsonNode>) {
        match self {
            JsonNode::Primitive { .. } => {}
            JsonNode::Array { children, .. } => pending.append(children),
            JsonNode::Object { children, .. } => {
                pending.extend(children.drain(..).map(|(_, node)| node));
            }
        }
    }
}

impl Drop for JsonNode {
    /// Drops the subtree from a list, not by recursion, so that a tree of any depth
    /// drops on a small stack.
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.release_children(&mut pending);
        while let Some(mut node) = pending.pop() {
            node.release_children(&mut pending);
        }
    }
}

/// An array or object that the parser has opened and not closed, with the members
/// that it has read.
enum OpenContainer {
    Array {
        values: Vec<Value>,
        children: Vec<JsonNode>,
    },
    /// `key` names the member that the parser reads next.
    Object {
        value: Value,
        children: Vec<(EcmaString, JsonNode)>,
        key: EcmaString,
    },
}

impl OpenContainer {
    fn push<H: Host>(&mut self, machine: &mut Machine<'_, H>, child: JsonNode) -> ParseResult<()> {
        match self {
            OpenContainer::Array { values, children } => {
                values.push(child.value());
                children.push(child);
            }
            OpenContainer::Object {
                value,
                children,
                key,
            } => {
                let key = std::mem::take(key);
                let atom = PropertyKey::Named(machine.intern(key.clone()));
                create_data_property(machine, *value, atom, child.value())
                    .map_err(ParseFailure::Runtime)?;
                // Mirror the property map: a duplicate key overwrites in place,
                // keeping its first-insertion position in enumeration order.
                match children.iter().position(|(name, _)| *name == key) {
                    Some(existing) => children[existing] = (key, child),
                    None => children.push((key, child)),
                }
            }
        }
        Ok(())
    }

    fn close<H: Host>(self, machine: &mut Machine<'_, H>) -> ParseResult<JsonNode> {
        match self {
            OpenContainer::Array { values, children } => {
                let value = allocate_array(machine, values).map_err(ParseFailure::Runtime)?;
                Ok(JsonNode::Array { value, children })
            }
            OpenContainer::Object {
                value, children, ..
            } => Ok(JsonNode::Object { value, children }),
        }
    }
}

/// InternalizeJSONProperty with source-text access. Keys and length are
/// enumerated from the live holder (a reviver may mutate `this` mid-walk);
/// the parse tree is consulted only to attach `context.source` to primitives
/// the parser itself produced. Once a live value no longer matches the
/// parse-created node, the node is dropped and no descendant sees a source
/// span. (Value-equal primitive rewrites are indistinguishable from
/// unmodified primitives here — the same approximation V8 makes when a
/// reviver writes back an equal primitive.)
#[allow(clippy::too_many_arguments)]
fn walk_reviver<H: Host>(
    machine: &mut Machine<'_, H>,
    holder: Value,
    key: EcmaString,
    node: Option<&JsonNode>,
    reviver: Value,
    source: &[u16],
    depth: usize,
) -> Result<Value, EvalFailure> {
    let property_key = PropertyKey::Named(machine.intern(key.clone()));
    let live = machine.with_native_roots(&[holder, reviver], |machine| {
        machine.get_property_key(holder, &property_key)
    })?;
    let matched = node.is_some_and(|node| node.value() == live);
    let matched_node = if matched { node } else { None };
    machine.with_native_roots(&[holder, live, reviver], |machine| {
        if super::array::is_array(machine, live)? {
            if json_nesting_overflows(machine, depth) {
                return Err(json_depth_error());
            }
            let child_nodes: Option<&[JsonNode]> = match matched_node {
                Some(JsonNode::Array { children, .. }) => Some(children.as_slice()),
                _ => None,
            };
            // Spec walks the live holder: revivers may mutate `this` before a
            // later sibling is visited, so the length snapshot and each lookup
            // come from the holder. Nodes only supply source spans.
            let length = length_of_array_like(machine, live)?;
            for index in 0..length {
                super::array::tick(machine)?;
                let name = EcmaString::encode(&index.to_string());
                let child_node = child_nodes.and_then(|children| children.get(index));
                let child = walk_reviver(
                    machine,
                    live,
                    name.clone(),
                    child_node,
                    reviver,
                    source,
                    depth + 1,
                )?;
                let key = PropertyKey::Named(machine.intern(name));
                if child == Value::UNDEFINED {
                    machine.internal_delete(live, &key)?;
                } else {
                    machine.with_native_roots(&[child], |machine| {
                        create_data_property(machine, live, key, child)
                    })?;
                }
            }
        } else if machine.is_object(live) {
            if json_nesting_overflows(machine, depth) {
                return Err(json_depth_error());
            }
            let child_nodes: Option<&[(EcmaString, JsonNode)]> = match matched_node {
                Some(JsonNode::Object { children, .. }) => Some(children.as_slice()),
                _ => None,
            };
            let names = machine.enumerable_keys(live)?;
            for name in names {
                super::array::tick(machine)?;
                let child_node = child_nodes.and_then(|children| {
                    children
                        .iter()
                        .find(|(candidate, _)| *candidate == name)
                        .map(|(_, node)| node)
                });
                let child = walk_reviver(
                    machine,
                    live,
                    name.clone(),
                    child_node,
                    reviver,
                    source,
                    depth + 1,
                )?;
                let key = PropertyKey::Named(machine.intern(name));
                if child == Value::UNDEFINED {
                    machine.internal_delete(live, &key)?;
                } else {
                    machine.with_native_roots(&[child], |machine| {
                        create_data_property(machine, live, key, child)
                    })?;
                }
            }
        }
        let context = machine
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.object_prototype),
                extensible: true,
                boxed_primitive: None,
            })
            .map_err(EvalFailure::Runtime)?;
        machine.with_native_roots(&[context], |machine| {
            if let Some(span) = matched_node.and_then(JsonNode::primitive_source) {
                let text = EcmaString::from_units(&source[span.0..span.1]);
                let text = allocate_string(machine, text)?;
                let source_key = PropertyKey::Named(machine.intern_str("source"));
                machine.with_native_roots(&[text], |machine| {
                    create_data_property(machine, context, source_key, text)
                })?;
            }
            let name = allocate_string(machine, key)?;
            machine.with_native_roots(&[name], |machine| {
                machine.call_value(reviver, holder, &[name, live, context])
            })
        })
    })
}

/// Parses JSON module source text (for example a `… with { type: "json" }`
/// import) into the fresh JSON tree bound by the module's default export.
/// The parser is shared with `JSON.parse` minus the reviver; grammar failures
/// surface as abrupt `SyntaxError` completions, matching JSON module
/// evaluation.
#[cfg(test)]
pub(crate) fn evaluate_json_module_source<H: Host>(
    machine: &mut Machine<'_, H>,
    source: &EcmaString,
) -> Result<Value, EvalFailure> {
    Ok(parse_root(machine, source)?.value())
}

// ---- JSON.stringify -------------------------------------------------------

/// One run of `JSON.stringify`. It writes the whole text into one builder, so a
/// deep value costs time in proportion to its text.
struct Serializer<'a> {
    replacer: Option<Value>,
    property_list: Option<&'a [EcmaString]>,
    gap: &'a EcmaString,
    /// The objects that the serializer is inside. A value that is in it again is a
    /// cycle.
    stack: HashSet<Value>,
    output: EcmaStringBuilder,
}

/// What a property gives after `toJSON`, the replacer and the unwrapping of a
/// primitive wrapper, before it is written.
enum Serialized {
    /// `undefined`, a function or a symbol: an object leaves the property out, and
    /// an array writes `null`.
    Omitted,
    Text(EcmaString),
    Array(Value),
    Object(Value),
}

fn stringify<H: Host>(
    machine: &mut Machine<'_, H>,
    _: Value,
    args: &[Value],
    _: bool,
) -> Result<BuiltinOutcome, EvalFailure> {
    let value = args.first().copied().unwrap_or(Value::UNDEFINED);
    let replacer = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let space = args.get(2).copied().unwrap_or(Value::UNDEFINED);

    machine.with_native_roots(&[value, replacer, space], |machine| {
        // Step order is observable: the replacer is classified (and replacer
        // arrays are fully enumerated) before `space` is unwrapped and coerced.
        let mut replacer_function = None;
        let mut property_list = None;
        if machine.is_object(replacer) {
            if machine.is_callable(replacer)? {
                replacer_function = Some(replacer);
            } else if super::array::is_array(machine, replacer)? {
                let length = length_of_array_like(machine, replacer)?;
                let mut seen: BTreeSet<EcmaString> = BTreeSet::new();
                let mut list = Vec::new();
                for index in 0..length {
                    super::array::tick(machine)?;
                    let key = PropertyKey::Named(machine.intern_str(&index.to_string()));
                    let item = machine.get_property_key(replacer, &key)?;
                    let item_key = machine.with_native_roots(&[item], |machine| {
                        let primitive = machine.unbox_primitive_or_self(item)?;
                        let is_wrapper = machine.is_object(item) && primitive != item;
                        Ok::<_, EvalFailure>(match primitive.decode() {
                            Some(Decoded::Int32(_) | Decoded::Number(_)) if is_wrapper => {
                                Some(machine.coerce_string_observable(item)?)
                            }
                            Some(Decoded::Int32(number)) => {
                                Some(EcmaString::encode(&(number as i32).to_string()))
                            }
                            Some(Decoded::Number(number)) => {
                                Some(EcmaString::encode(&crate::format_number(number)))
                            }
                            Some(Decoded::HeapRef(_))
                                if machine.string_value(primitive).is_some() && is_wrapper =>
                            {
                                Some(machine.coerce_string_observable(item)?)
                            }
                            Some(Decoded::HeapRef(_)) => machine.string_value(primitive),
                            _ => None,
                        })
                    })?;
                    if let Some(key) = item_key
                        && seen.insert(key.clone())
                    {
                        list.push(key);
                    }
                }
                property_list = Some(list);
            }
        }

        // Number wrapper -> observable ToNumber, String wrapper -> observable
        // ToString; a plain object (or any other value) leaves the gap empty.
        let primitive_space = machine.unbox_primitive_or_self(space)?;
        let space_is_wrapper = machine.is_object(space) && primitive_space != space;
        let gap = match primitive_space.decode() {
            Some(Decoded::Int32(_)) | Some(Decoded::Number(_)) if space_is_wrapper => {
                let number = machine.coerce_number_observable(space)?;
                match number.decode() {
                    Some(Decoded::Int32(number)) => gap_from_count(f64::from(number as i32)),
                    Some(Decoded::Number(number)) => gap_from_count(number),
                    _ => unreachable!("ToNumber returns a number"),
                }
            }
            Some(Decoded::Int32(number)) => gap_from_count(f64::from(number as i32)),
            Some(Decoded::Number(number)) => gap_from_count(number),
            Some(Decoded::HeapRef(_))
                if machine.string_value(primitive_space).is_some() && space_is_wrapper =>
            {
                gap_from_string(machine.coerce_string_observable(space)?)
            }
            Some(Decoded::HeapRef(_)) => machine
                .string_value(primitive_space)
                .map_or_else(EcmaString::default, gap_from_string),
            _ => EcmaString::default(),
        };

        let wrapper = machine
            .allocate(HeapEntry::Object {
                properties: PropertyMap::default(),
                prototype: Some(machine.intrinsics.object_prototype),
                extensible: true,
                boxed_primitive: None,
            })
            .map_err(EvalFailure::Runtime)?;
        machine.with_native_roots(&[wrapper], |machine| {
            let root_key = EcmaString::default();
            let root_atom = PropertyKey::Named(machine.intern(root_key.clone()));
            create_data_property(machine, wrapper, root_atom, value)?;
            let mut serializer = Serializer {
                replacer: replacer_function,
                property_list: property_list.as_deref(),
                gap: &gap,
                stack: HashSet::new(),
                output: EcmaStringBuilder::new(),
            };
            match serializer.property(machine, wrapper, root_key, 0)? {
                Serialized::Omitted => Ok(BuiltinOutcome::Value(Value::UNDEFINED)),
                root => {
                    serializer.write(machine, root, 0)?;
                    let text = serializer.output.finish();
                    Ok(BuiltinOutcome::Value(allocate_string(machine, text)?))
                }
            }
        })
    })
}

fn gap_from_count(number: f64) -> EcmaString {
    let count = if number.is_nan() || number <= 0.0 {
        0
    } else if !number.is_finite() {
        MAX_GAP_UNITS
    } else {
        (number.trunc() as usize).min(MAX_GAP_UNITS)
    };
    EcmaString::encode(&" ".repeat(count))
}

fn gap_from_string(text: EcmaString) -> EcmaString {
    text.slice_units(0..text.len_units().min(MAX_GAP_UNITS))
        .expect("range is bounded by the string length")
}

impl Serializer<'_> {
    /// SerializeJSONProperty up to its text: every step that the program can
    /// observe, in the order of the spec. An object writes the key of a member only
    /// when this gives more than [`Serialized::Omitted`].
    fn property<H: Host>(
        &self,
        machine: &mut Machine<'_, H>,
        holder: Value,
        key: EcmaString,
        depth: usize,
    ) -> Result<Serialized, EvalFailure> {
        if json_nesting_overflows(machine, depth) {
            return Err(json_depth_error());
        }
        let replacer_root = self.replacer.unwrap_or(Value::UNDEFINED);
        let property_key = PropertyKey::Named(machine.intern(key.clone()));
        let mut value = machine.with_native_roots(&[holder, replacer_root], |machine| {
            machine.get_property_key(holder, &property_key)
        })?;
        if machine.is_object(value) || super::bigint::is_bigint(machine, value)? {
            let to_json = machine
                .with_native_roots(&[holder, value, replacer_root], |machine| {
                    machine.get_named_property(value, "toJSON")
                })?;
            if machine.is_callable(to_json)? {
                value = machine.with_native_roots(
                    &[holder, value, to_json, replacer_root],
                    |machine| {
                        let key_value = allocate_string(machine, key.clone())?;
                        machine.with_native_roots(&[key_value], |machine| {
                            machine.call_value(to_json, value, &[key_value])
                        })
                    },
                )?;
            }
        }
        if let Some(replacer) = self.replacer {
            value = machine.with_native_roots(&[holder, value, replacer], |machine| {
                let key_value = allocate_string(machine, key)?;
                machine.with_native_roots(&[key_value], |machine| {
                    machine.call_value(replacer, holder, &[key_value, value])
                })
            })?;
        }
        let primitive = machine.unbox_primitive_or_self(value)?;
        let is_wrapper = machine.is_object(value) && primitive != value;
        let value = if is_wrapper {
            machine.with_native_roots(&[holder, value, primitive, replacer_root], |machine| {
                Ok::<_, EvalFailure>(match primitive.decode() {
                    Some(Decoded::Int32(_) | Decoded::Number(_)) => {
                        machine.coerce_number_observable(value)?
                    }
                    Some(Decoded::Boolean(_)) => primitive,
                    Some(Decoded::HeapRef(_)) if machine.string_value(primitive).is_some() => {
                        let coerced = machine.coerce_string_observable(value)?;
                        allocate_string(machine, coerced)?
                    }
                    Some(Decoded::HeapRef(_)) => {
                        super::bigint::json_reject(machine, primitive)?;
                        value
                    }
                    _ => value,
                })
            })?
        } else {
            value
        };
        machine.with_native_roots(&[holder, value, replacer_root], |machine| {
            super::bigint::json_reject(machine, value)?;
            let text = |text: &str| Serialized::Text(EcmaString::encode(text));
            Ok(match value.decode() {
                Some(Decoded::Null) => text("null"),
                Some(Decoded::Boolean(value)) => text(if value { "true" } else { "false" }),
                Some(Decoded::Int32(value)) => text(&(value as i32).to_string()),
                Some(Decoded::Number(value)) if value.is_finite() => {
                    text(&crate::format_number(value))
                }
                Some(Decoded::Number(_)) => text("null"),
                Some(Decoded::HeapRef(_)) => {
                    if let Some(string) = machine.string_value(value) {
                        Serialized::Text(quote(&string))
                    } else if let Some(raw) = raw_json_text(machine, value) {
                        Serialized::Text(raw)
                    } else if !machine.is_object(value) {
                        Serialized::Omitted
                    } else {
                        let is_array = super::array::is_array(machine, value)?;
                        if machine.is_callable(value)? && !is_array {
                            Serialized::Omitted
                        } else if is_array {
                            Serialized::Array(value)
                        } else {
                            Serialized::Object(value)
                        }
                    }
                }
                Some(Decoded::Undefined | Decoded::Hole | Decoded::Uninitialized) | None => {
                    Serialized::Omitted
                }
            })
        })
    }

    /// Writes a value that [`Self::property`] gave at `depth`. An array element
    /// that was left out is `null`.
    fn write<H: Host>(
        &mut self,
        machine: &mut Machine<'_, H>,
        value: Serialized,
        depth: usize,
    ) -> Result<(), EvalFailure> {
        let (container, is_array) = match value {
            Serialized::Omitted => {
                self.output.push_utf8("null");
                return Ok(());
            }
            Serialized::Text(text) => {
                append(&mut self.output, &text);
                return Ok(());
            }
            Serialized::Array(array) => (array, true),
            Serialized::Object(object) => (object, false),
        };
        if !self.stack.insert(container) {
            return Err(type_error("Converting circular structure to JSON"));
        }
        let result = machine.with_native_roots(&[container], |machine| {
            if is_array {
                self.array(machine, container, depth)
            } else {
                self.object(machine, container, depth)
            }
        });
        self.stack.remove(&container);
        result
    }

    fn array<H: Host>(
        &mut self,
        machine: &mut Machine<'_, H>,
        array: Value,
        depth: usize,
    ) -> Result<(), EvalFailure> {
        let length = length_of_array_like(machine, array)?;
        self.output.push_unit(u16::from(b'['));
        for index in 0..length {
            super::array::tick(machine)?;
            self.open_member(index == 0, depth);
            let element = self.property(
                machine,
                array,
                EcmaString::encode(&index.to_string()),
                depth + 1,
            )?;
            self.write(machine, element, depth + 1)?;
        }
        self.close(b']', length != 0, depth);
        Ok(())
    }

    fn object<H: Host>(
        &mut self,
        machine: &mut Machine<'_, H>,
        object: Value,
        depth: usize,
    ) -> Result<(), EvalFailure> {
        let keys = self
            .property_list
            .map_or_else(|| machine.enumerable_keys(object), |keys| Ok(keys.to_vec()))?;
        self.output.push_unit(u16::from(b'{'));
        let mut empty = true;
        for key in keys {
            super::array::tick(machine)?;
            let member = self.property(machine, object, key.clone(), depth + 1)?;
            if matches!(member, Serialized::Omitted) {
                continue;
            }
            self.open_member(empty, depth);
            empty = false;
            append(&mut self.output, &quote(&key));
            self.output.push_unit(u16::from(b':'));
            if !self.gap.is_empty() {
                self.output.push_unit(u16::from(b' '));
            }
            self.write(machine, member, depth + 1)?;
        }
        self.close(b'}', !empty, depth);
        Ok(())
    }

    /// Writes what comes before a member of a container at `depth`: a comma after
    /// the first member, and with a gap a new line and the indent of the member.
    fn open_member(&mut self, first: bool, depth: usize) {
        if !first {
            self.output.push_unit(u16::from(b','));
        }
        if !self.gap.is_empty() {
            self.output.push_unit(u16::from(b'\n'));
            self.indent(depth + 1);
        }
    }

    /// Ends a container at `depth`. With a gap, the close of a container that has
    /// members goes on a new line at the indent of the container.
    fn close(&mut self, close: u8, has_members: bool, depth: usize) {
        if has_members && !self.gap.is_empty() {
            self.output.push_unit(u16::from(b'\n'));
            self.indent(depth);
        }
        self.output.push_unit(u16::from(close));
    }

    fn indent(&mut self, depth: usize) {
        for _ in 0..depth {
            append(&mut self.output, self.gap);
        }
    }
}

fn append(output: &mut EcmaStringBuilder, text: &EcmaString) {
    for &unit in text.as_units() {
        output.push_unit(unit);
    }
}

fn push_escape(output: &mut EcmaStringBuilder, escape: &str) {
    output.push_utf8(escape);
}

fn push_hex_escape(output: &mut EcmaStringBuilder, unit: u16) {
    output.push_utf8(&format!("\\u{unit:04x}"));
}

fn quote(text: &EcmaString) -> EcmaString {
    let mut output = EcmaStringBuilder::new();
    output.push_unit(u16::from(b'"'));
    let units = text.as_units();
    let mut offset = 0;
    while offset < units.len() {
        let unit = units[offset];
        match unit {
            0x0022 => push_escape(&mut output, "\\\""),
            0x005C => push_escape(&mut output, "\\\\"),
            0x0008 => push_escape(&mut output, "\\b"),
            0x000C => push_escape(&mut output, "\\f"),
            0x000A => push_escape(&mut output, "\\n"),
            0x000D => push_escape(&mut output, "\\r"),
            0x0009 => push_escape(&mut output, "\\t"),
            0x0000..=0x001F => push_hex_escape(&mut output, unit),
            0xD800..=0xDBFF
                if units
                    .get(offset + 1)
                    .is_some_and(|next| (0xDC00..=0xDFFF).contains(next)) =>
            {
                output.push_unit(unit);
                offset += 1;
                output.push_unit(units[offset]);
            }
            0xD800..=0xDFFF => push_hex_escape(&mut output, unit),
            _ => output.push_unit(unit),
        }
        offset += 1;
    }
    output.push_unit(u16::from(b'"'));
    output.finish()
}

// ---- edge parser -----------------------------------------------------------
//
// A recursive-descent JSON grammar over UTF-16 units that builds the value
// tree with CreateDataProperty semantics and records the source span of
// every primitive for reviver `context.source`.

struct Parser<'a> {
    source: &'a [u16],
    pos: usize,
}

enum ParseFailure {
    Syntax(String),
    Runtime(EvalFailure),
}

type ParseResult<T> = Result<T, ParseFailure>;

impl<'a> Parser<'a> {
    fn new(source: &'a [u16]) -> Self {
        Self { source, pos: 0 }
    }

    fn ws(&mut self) {
        while self
            .peek()
            .is_some_and(|unit| matches!(unit, 0x20 | 0x0A | 0x0D | 0x09))
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u16> {
        self.source.get(self.pos).copied()
    }

    /// Reads one JSON value. The arrays and objects that are open wait in a list, not
    /// on the Rust stack, so text of any depth parses, as in V8.
    fn value<H: Host>(&mut self, machine: &mut Machine<'_, H>) -> ParseResult<JsonNode> {
        let mut open: Vec<OpenContainer> = Vec::new();
        loop {
            self.ws();
            let mut node = match self.peek() {
                Some(unit) if unit == u16::from(b'[') => {
                    self.pos += 1;
                    self.ws();
                    if self.peek() != Some(u16::from(b']')) {
                        open.push(OpenContainer::Array {
                            values: Vec::new(),
                            children: Vec::new(),
                        });
                        continue;
                    }
                    self.pos += 1;
                    let value =
                        allocate_array(machine, Vec::new()).map_err(ParseFailure::Runtime)?;
                    JsonNode::Array {
                        value,
                        children: Vec::new(),
                    }
                }
                Some(unit) if unit == u16::from(b'{') => {
                    self.pos += 1;
                    self.ws();
                    let object = machine
                        .allocate(HeapEntry::Object {
                            properties: PropertyMap::default(),
                            prototype: Some(machine.intrinsics.object_prototype),
                            extensible: true,
                            boxed_primitive: None,
                        })
                        .map_err(EvalFailure::Runtime)
                        .map_err(ParseFailure::Runtime)?;
                    if self.peek() != Some(u16::from(b'}')) {
                        let key = self.member_key()?;
                        open.push(OpenContainer::Object {
                            value: object,
                            children: Vec::new(),
                            key,
                        });
                        continue;
                    }
                    self.pos += 1;
                    JsonNode::Object {
                        value: object,
                        children: Vec::new(),
                    }
                }
                _ => self.primitive(machine)?,
            };
            // `node` is the next member of the innermost open container. Close
            // every container that ends after it.
            loop {
                let Some(container) = open.last_mut() else {
                    return Ok(node);
                };
                container.push(machine, node)?;
                self.ws();
                let close = match container {
                    OpenContainer::Array { .. } => b']',
                    OpenContainer::Object { .. } => b'}',
                };
                match self.peek() {
                    Some(unit) if unit == u16::from(b',') => {
                        self.pos += 1;
                        self.ws();
                        if let OpenContainer::Object { key, .. } = container {
                            *key = self.member_key()?;
                        }
                        break;
                    }
                    Some(unit) if unit == u16::from(close) => {
                        self.pos += 1;
                        node = open.pop().expect("a container is open").close(machine)?;
                    }
                    _ => return Err(ParseFailure::Syntax(self.error_unexpected())),
                }
            }
        }
    }

    /// Reads the key of an object member and the `:` after it.
    fn member_key(&mut self) -> ParseResult<EcmaString> {
        if self.peek() != Some(u16::from(b'"')) {
            return Err(ParseFailure::Syntax(
                self.at("Expected property name or '}' in JSON"),
            ));
        }
        let key = self.string()?;
        self.ws();
        if self.peek() != Some(u16::from(b':')) {
            return Err(ParseFailure::Syntax(
                self.at("Expected ':' after property name in JSON"),
            ));
        }
        self.pos += 1;
        Ok(key)
    }

    fn primitive<H: Host>(&mut self, machine: &mut Machine<'_, H>) -> ParseResult<JsonNode> {
        let start = self.pos;
        match self.peek() {
            Some(unit) if unit == u16::from(b'n') => {
                self.literal("null")?;
                Ok(JsonNode::Primitive {
                    value: Value::NULL,
                    source: (start, self.pos),
                })
            }
            Some(unit) if unit == u16::from(b't') => {
                self.literal("true")?;
                Ok(JsonNode::Primitive {
                    value: Value::TRUE,
                    source: (start, self.pos),
                })
            }
            Some(unit) if unit == u16::from(b'f') => {
                self.literal("false")?;
                Ok(JsonNode::Primitive {
                    value: Value::FALSE,
                    source: (start, self.pos),
                })
            }
            Some(unit) if unit == u16::from(b'"') => self.string().and_then(|text| {
                allocate_string(machine, text)
                    .map(|value| JsonNode::Primitive {
                        value,
                        source: (start, self.pos),
                    })
                    .map_err(ParseFailure::Runtime)
            }),
            Some(unit)
                if unit == u16::from(b'-')
                    || (u16::from(b'0')..=u16::from(b'9')).contains(&unit) =>
            {
                self.number().map(|value| JsonNode::Primitive {
                    value,
                    source: (start, self.pos),
                })
            }
            _ => Err(ParseFailure::Syntax(self.error_unexpected())),
        }
    }

    fn literal(&mut self, literal: &str) -> ParseResult<()> {
        let matches = self.source[self.pos..]
            .iter()
            .zip(literal.bytes())
            .take(literal.len())
            .all(|(unit, byte)| *unit == u16::from(byte));
        if matches && self.source.len() >= self.pos + literal.len() {
            self.pos += literal.len();
            Ok(())
        } else {
            Err(ParseFailure::Syntax(self.error_unexpected()))
        }
    }

    fn string(&mut self) -> ParseResult<EcmaString> {
        self.pos += 1;
        let mut output = EcmaStringBuilder::new();
        loop {
            let Some(unit) = self.peek() else {
                return Err(ParseFailure::Syntax(self.at("Unterminated string in JSON")));
            };
            self.pos += 1;
            if unit == u16::from(b'"') {
                return Ok(output.finish());
            }
            if unit == u16::from(b'\\') {
                let Some(escape) = self.peek() else {
                    return Err(ParseFailure::Syntax(self.at("Unterminated string in JSON")));
                };
                self.pos += 1;
                match escape {
                    unit if unit == u16::from(b'"') => output.push_unit(u16::from(b'"')),
                    unit if unit == u16::from(b'\\') => output.push_unit(u16::from(b'\\')),
                    unit if unit == u16::from(b'/') => output.push_unit(u16::from(b'/')),
                    unit if unit == u16::from(b'b') => output.push_unit(0x0008),
                    unit if unit == u16::from(b'f') => output.push_unit(0x000C),
                    unit if unit == u16::from(b'n') => output.push_unit(0x000A),
                    unit if unit == u16::from(b'r') => output.push_unit(0x000D),
                    unit if unit == u16::from(b't') => output.push_unit(0x0009),
                    unit if unit == u16::from(b'u') => output.push_unit(self.hex_unit()?),
                    _ => return Err(ParseFailure::Syntax(self.error_unexpected())),
                }
            } else if unit <= 0x001F {
                return Err(ParseFailure::Syntax(self.error_unexpected()));
            } else {
                output.push_unit(unit);
            }
        }
    }

    fn hex_unit(&mut self) -> ParseResult<u16> {
        if self.pos + 4 > self.source.len() {
            return Err(ParseFailure::Syntax(self.error_unexpected()));
        }
        let mut value = 0_u16;
        for &unit in &self.source[self.pos..self.pos + 4] {
            let digit = match unit {
                unit if (u16::from(b'0')..=u16::from(b'9')).contains(&unit) => {
                    unit - u16::from(b'0')
                }
                unit if (u16::from(b'a')..=u16::from(b'f')).contains(&unit) => {
                    unit - u16::from(b'a') + 10
                }
                unit if (u16::from(b'A')..=u16::from(b'F')).contains(&unit) => {
                    unit - u16::from(b'A') + 10
                }
                _ => return Err(ParseFailure::Syntax(self.error_unexpected())),
            };
            value = value * 16 + digit;
        }
        self.pos += 4;
        Ok(value)
    }

    fn number(&mut self) -> ParseResult<Value> {
        let start = self.pos;
        if self.peek() == Some(u16::from(b'-')) {
            self.pos += 1;
        }
        if self.peek() == Some(u16::from(b'0')) {
            self.pos += 1;
            if self
                .peek()
                .is_some_and(|unit| (u16::from(b'0')..=u16::from(b'9')).contains(&unit))
            {
                return Err(ParseFailure::Syntax(self.at("Unexpected number in JSON")));
            }
        } else {
            self.digits()?;
        }
        if self.peek() == Some(u16::from(b'.')) {
            self.pos += 1;
            self.digits()?;
        }
        if self
            .peek()
            .is_some_and(|unit| unit == u16::from(b'e') || unit == u16::from(b'E'))
        {
            self.pos += 1;
            if self
                .peek()
                .is_some_and(|unit| unit == u16::from(b'+') || unit == u16::from(b'-'))
            {
                self.pos += 1;
            }
            self.digits()?;
        }
        let bytes: Vec<u8> = self.source[start..self.pos]
            .iter()
            .map(|unit| *unit as u8)
            .collect();
        let number = std::str::from_utf8(&bytes)
            .ok()
            .and_then(|text| text.parse::<f64>().ok())
            .ok_or_else(|| ParseFailure::Syntax(self.error_unexpected()))?;
        Ok(crate::number_value(number))
    }

    fn digits(&mut self) -> ParseResult<()> {
        let start = self.pos;
        while self
            .peek()
            .is_some_and(|unit| (u16::from(b'0')..=u16::from(b'9')).contains(&unit))
        {
            self.pos += 1;
        }
        (self.pos != start)
            .then_some(())
            .ok_or_else(|| ParseFailure::Syntax(self.error_unexpected()))
    }

    fn error_unexpected(&self) -> String {
        match self.peek() {
            None => self.at("Unexpected end of JSON input"),
            Some(unit) if unit <= 0x7F => self.at(&format!(
                "Unexpected token '{}' in JSON",
                char::from_u32(u32::from(unit)).expect("ASCII unit is scalar")
            )),
            Some(unit) => self.at(&format!("Unexpected code unit U+{unit:04X} in JSON")),
        }
    }

    fn at(&self, message: &str) -> String {
        let prefix = &self.source[..self.pos.min(self.source.len())];
        let line = prefix
            .iter()
            .filter(|unit| **unit == u16::from(b'\n'))
            .count()
            + 1;
        let column = prefix
            .iter()
            .rposition(|unit| *unit == u16::from(b'\n'))
            .map_or(prefix.len() + 1, |offset| prefix.len() - offset);
        format!(
            "{message} at position {} (line {line} column {column})",
            self.pos
        )
    }
}

#[cfg(test)]
mod tests;
