//! Semantic analysis: the first real checker slice over an immutable
//! [`SourceFile`].
//!
//! The checker never mutates the syntax tree. It builds three immutable models
//! from one traversal: a lexical [`Scope`] tree, a [`Symbol`] table populated by
//! binding declarations, and an interned structural [`TypeTable`] used by the
//! named type algebra and the [`relations`] queries. Binding detects duplicate
//! declarations, reference resolution detects unresolved local names, and
//! variable initializers are checked against their annotations. Its diagnostics
//! are merged with the front-end hard warnings and returned in canonical order
//! alongside the [`SemanticModel`], following the crate's `Recovered` contract.
//!
//! Scope-tree, symbol-table, and type-table population lives in [`binder`];
//! assignability, subtyping, and variance live in [`relations`]; type-parameter
//! inference, contextual signatures, and inference priorities live in
//! [`inference`]; control-flow narrowing and contextual typing live in
//! [`narrowing`]; JSX namespace resolution, intrinsic lookup, and factory
//! props checking live in [`jsx`]; this module keeps the public entry points
//! and linked multi-file checking.

pub(crate) mod binder;
pub mod conditional_types;
pub mod decorators;
#[rustfmt::skip]
#[path = "generated/diagnostic_messages.rs"]
pub mod diagnostic_messages;
pub mod enum_namespace;
pub mod inference;
pub(crate) mod intrinsic_environment;
pub mod jsx;
pub mod narrowing;
pub mod overloads;
pub mod relations;

mod type_display;
pub(crate) mod unused_imports;
pub(crate) mod unused_locals;
pub(crate) mod unused_reads;
pub use type_display::{render_type, render_type_annotated, render_type_declaration};

use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::fmt;

use bamts_bytecode::EcmaString;
use bamts_cancel::{CancellationToken, Cancelled};

pub(crate) use binder::{
    Binder, EnumBindingView, ImportedSymbolType, bind_source_with_cancel,
    bind_source_with_environment_and_cancel, bind_source_with_environment_and_imports_with_cancel,
    is_numeric_enum_initializer, source_is_module,
};
pub use binder::{
    DeclarationOccurrence, PropertyType, Scope, ScopeId, ScopeKind, SemanticModel, Symbol,
    SymbolId, SymbolKind, Type, TypeId, TypeTable,
};
pub use inference::{
    InferenceContext, InferenceParameter, InferencePriority, InferenceProvenance,
    InferredTypeArgument, InferredTypeArguments,
};
pub use intrinsic_environment::{global_lib_decl_file, lib_decl_files_for_global};
pub use narrowing::{
    FlowKey, FlowNodeId, GuardResolver, NarrowingContext, NarrowingGuard, TypeofName,
};
pub use relations::{RelationHazard, TypeRelation};

use crate::diagnostic::{Diagnostic, DiagnosticCode, Recovered};
use crate::enum_plan::{self, EnumDeclarationBinding};
use crate::lint::{LintProfile, LintTable};
use crate::source::{ScriptKind, SourceId, TextRange, Utf16Pos};
use crate::syntax::{
    ExternalModuleReference, IdentifierNode, ImportBinding, ModuleExportName, NodeId, SourceFile,
    Statement, TokenKind,
};
use crate::warning::analyze_warnings;
use intrinsic_environment::{GlobalEnvironment, LibSet};

/// Diagnostic emitted when a block-scoped name redeclares an existing binding.
pub const DUPLICATE_DECLARATION: DiagnosticCode = DiagnosticCode::new("BAMTS-C001");
/// Diagnostic emitted when a value reference resolves to no local binding.
pub const CANNOT_FIND_NAME: DiagnosticCode = DiagnosticCode::new("BAMTS-C002");
/// Diagnostic emitted when a type reference resolves to no local type name.
pub const CANNOT_FIND_TYPE: DiagnosticCode = DiagnosticCode::new("BAMTS-C003");
/// Diagnostic emitted when a qualified type name's left side is not a namespace.
pub const CANNOT_FIND_NAMESPACE: DiagnosticCode = DiagnosticCode::new("BAMTS-C013");
/// Diagnostic emitted when an initializer is not assignable to its annotation.
pub const TYPE_NOT_ASSIGNABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C004");
/// Diagnostic emitted when an imported const-enum member cannot be resolved.
pub const IMPORTED_CONST_ENUM_UNRESOLVED: DiagnosticCode = DiagnosticCode::new("BAMTS-C012");
/// Diagnostic emitted when a const-enum export-star lookup has multiple candidates.
pub const IMPORTED_CONST_ENUM_AMBIGUOUS: DiagnosticCode = DiagnosticCode::new("BAMTS-C016");
/// Diagnostic emitted when a const-enum re-export chain cycles.
pub const IMPORTED_CONST_ENUM_CYCLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C014");
/// Diagnostic emitted when an imported const-enum member was not already constant.
pub const IMPORTED_CONST_ENUM_NONCONSTANT: DiagnosticCode = DiagnosticCode::new("BAMTS-C015");
/// Diagnostic emitted when a `with` statement appears in a context that forbids it.
pub const WITH_STATEMENT_NOT_ALLOWED: DiagnosticCode = DiagnosticCode::new("BAMTS-C023");
/// Diagnostic emitted when `eval` or `arguments` binds, assigns, or updates in
/// strict code outside a class or module. Corresponds to TypeScript's TS1100.
pub const EVAL_OR_ARGUMENTS_IN_STRICT_MODE: DiagnosticCode = DiagnosticCode::new("TS1100");
/// Diagnostic emitted when `eval` or `arguments` binds, assigns, or updates
/// inside a class body. Corresponds to TypeScript's TS1210.
pub const EVAL_OR_ARGUMENTS_IN_CLASS: DiagnosticCode = DiagnosticCode::new("TS1210");
/// Diagnostic emitted when `eval` or `arguments` binds, assigns, or updates in
/// a module outside a class body. Corresponds to TypeScript's TS1215.
pub const EVAL_OR_ARGUMENTS_IN_MODULE: DiagnosticCode = DiagnosticCode::new("TS1215");
/// Diagnostic emitted when an export assignment is mixed with another export.
pub const MIXED_EXPORT_ASSIGNMENT: DiagnosticCode = DiagnosticCode::new("BAMTS-C017");
/// Diagnostic emitted when a parameter carries a decorator.
pub const PARAMETER_DECORATOR_NOT_SUPPORTED: DiagnosticCode = DiagnosticCode::new("BAMTS-C018");
/// Diagnostic emitted when a constructor carries a decorator.
pub const CONSTRUCTOR_DECORATOR_NOT_SUPPORTED: DiagnosticCode = DiagnosticCode::new("BAMTS-C019");
/// Diagnostic emitted when an intrinsic JSX tag is absent from `JSX.IntrinsicElements`.
pub const JSX_INTRINSIC_ELEMENT_NOT_FOUND: DiagnosticCode = DiagnosticCode::new("BAMTS-C020");
/// Diagnostic emitted when a JSX tag's value type is neither callable nor constructible.
pub const JSX_ELEMENT_TYPE_NOT_CALLABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C021");
/// Diagnostic emitted when JSX attributes are not assignable to the element's props type.
pub const JSX_ATTRIBUTES_NOT_ASSIGNABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C022");
/// Diagnostic emitted when a `super` expression is not followed by an argument
/// list or member access.
pub const BARE_SUPER_EXPRESSION: DiagnosticCode = DiagnosticCode::new("BAMTS-C024");
/// Diagnostic emitted when `super` is referenced in a class with no base class.
pub const SUPER_REFERENCE_NON_DERIVED: DiagnosticCode = DiagnosticCode::new("BAMTS-C025");
/// Diagnostic emitted when a `super(...)` call appears outside a constructor or
/// inside a function nested in a constructor.
pub const SUPER_CALL_OUTSIDE_CONSTRUCTOR: DiagnosticCode = DiagnosticCode::new("BAMTS-C026");
/// Diagnostic emitted when a `super(...)` call appears in constructor parameter
/// initializers.
pub const SUPER_CALL_IN_CONSTRUCTOR_ARGUMENTS: DiagnosticCode = DiagnosticCode::new("BAMTS-C027");
/// Diagnostic emitted when a derived constructor has no legal `super()` call.
pub const DERIVED_CONSTRUCTOR_MISSING_SUPER: DiagnosticCode = DiagnosticCode::new("BAMTS-C068");

const DUPLICATE_MESSAGE: &str = "A block-scoped declaration cannot redeclare an existing binding.";
const CANNOT_FIND_NAME_MESSAGE: &str = "Cannot find name in any enclosing scope.";
const CANNOT_FIND_TYPE_MESSAGE: &str = "Cannot find type name in any enclosing scope.";
const CANNOT_FIND_NAMESPACE_MESSAGE: &str = "Cannot find namespace in any enclosing scope.";
const CANNOT_FIND_NAME_LIB_GATED_MESSAGE: &str =
    "Cannot find name. Do you need to change your target library?";
const NOT_ASSIGNABLE_MESSAGE: &str = "Initializer type is not assignable to the annotated type.";
/// Diagnostic emitted when a class property has no initializer and is not
/// definitely assigned in the constructor.
pub const PROPERTY_NOT_INITIALIZED: DiagnosticCode = DiagnosticCode::new("BAMTS-C028");
/// Diagnostic emitted when an assignment target resolves to a function.
pub const SUPER_BEFORE_THIS: DiagnosticCode = DiagnosticCode::new("BAMTS-C090");
pub const SUPER_BEFORE_SUPER_PROPERTY: DiagnosticCode = DiagnosticCode::new("BAMTS-C091");
pub const SUPER_FIELD_VIA_SUPER: DiagnosticCode = DiagnosticCode::new("BAMTS-C092");
pub const SUPER_STATIC_MEMBER_VIA_SUPER: DiagnosticCode = DiagnosticCode::new("BAMTS-C093");
pub const BLOCK_SCOPED_USED_BEFORE_DECLARATION: DiagnosticCode = DiagnosticCode::new("BAMTS-C094");
pub const CLASS_USED_BEFORE_DECLARATION: DiagnosticCode = DiagnosticCode::new("BAMTS-C095");
pub const ENUM_USED_BEFORE_DECLARATION: DiagnosticCode = DiagnosticCode::new("BAMTS-C096");
pub const REST_PARAMETER_NOT_LAST: DiagnosticCode = DiagnosticCode::new("BAMTS-C097");
pub const INTERFACE_NAME_IS_PRIMITIVE: DiagnosticCode = DiagnosticCode::new("BAMTS-C098");
pub const SUPER_PROPERTY_NOT_METHOD: DiagnosticCode = DiagnosticCode::new("BAMTS-C099");
pub const PARAMETER_INITIALIZER_IN_SIGNATURE: DiagnosticCode = DiagnosticCode::new("BAMTS-C100");
pub const DUPLICATE_LABEL: DiagnosticCode = DiagnosticCode::new("BAMTS-C101");
pub const BREAK_TARGET_NOT_ENCLOSING: DiagnosticCode = DiagnosticCode::new("BAMTS-C102");
pub const BREAK_TARGET_CROSSES_FUNCTION: DiagnosticCode = DiagnosticCode::new("BAMTS-C103");
/// Diagnostic emitted when an inferred value is recursively referenced by its initializer.
pub const IMPLICIT_ANY_FROM_INITIALIZER_CYCLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C104");
/// Diagnostic emitted when an inferred named callable return is recursively referenced.
pub const IMPLICIT_ANY_RETURN_FROM_CYCLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C105");
/// Diagnostic emitted when an inferred anonymous callable return is recursively referenced.
pub const IMPLICIT_ANY_ANONYMOUS_RETURN_FROM_CYCLE: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C106");
/// Diagnostic emitted when an unannotated rest parameter's inferred type is not an array type.
pub const REST_PARAMETER_ARRAY_TYPE: DiagnosticCode = DiagnosticCode::new("BAMTS-C107");
pub(crate) const BREAK_TARGET_CROSSES_FUNCTION_MESSAGE: &str =
    "Jump target cannot cross function boundary.";
pub(crate) const BREAK_TARGET_NOT_ENCLOSING_MESSAGE: &str =
    "A 'break' statement can only jump to a label of an enclosing statement.";
pub(crate) const PARAMETER_INITIALIZER_IN_SIGNATURE_MESSAGE: &str =
    "A parameter initializer is only allowed in a function or constructor implementation.";
pub(crate) const SUPER_PROPERTY_NOT_METHOD_MESSAGE: &str =
    "Only public and protected methods of the base class are accessible via the 'super' keyword.";
pub(crate) const REST_PARAMETER_NOT_LAST_MESSAGE: &str =
    "A rest parameter must be last in a parameter list.";
pub(crate) const REST_PARAMETER_ARRAY_TYPE_MESSAGE: &str =
    "A rest parameter must be of an array type.";
pub const ASSIGNMENT_TO_FUNCTION: DiagnosticCode = DiagnosticCode::new("BAMTS-C029");
/// Diagnostic emitted when an assignment target resolves to a namespace.
pub const ASSIGNMENT_TO_NAMESPACE: DiagnosticCode = DiagnosticCode::new("BAMTS-C030");
/// Diagnostic emitted when the left-hand side of a `for...in` statement is not a
/// variable or property access.
pub const FOR_IN_LEFT_HAND_SIDE_INVALID: DiagnosticCode = DiagnosticCode::new("BAMTS-C031");
/// Diagnostic emitted when a `for...in` statement uses a `using` declaration as
/// its left-hand side.
pub const USING_DECLARATION_IN_FOR_IN: DiagnosticCode = DiagnosticCode::new("BAMTS-C032");
/// Diagnostic emitted when a `for...in` statement uses an `await using`
/// declaration as its left-hand side.
pub const AWAIT_USING_DECLARATION_IN_FOR_IN: DiagnosticCode = DiagnosticCode::new("BAMTS-C033");
/// Diagnostic emitted when a `using` or `await using` declaration uses a binding
/// pattern instead of a single identifier.
pub const USING_DECLARATION_BINDING_PATTERN: DiagnosticCode = DiagnosticCode::new("BAMTS-C034");
/// Diagnostic emitted when a `using` or `await using` declaration lacks an
/// initializer outside a `for...of` head.
pub const USING_DECLARATION_MISSING_INITIALIZER: DiagnosticCode = DiagnosticCode::new("BAMTS-C035");
/// Diagnostic emitted when an assignment or update target is not a variable or
/// property access.
pub const INVALID_ASSIGNMENT_TARGET: DiagnosticCode = DiagnosticCode::new("BAMTS-C036");
/// Diagnostic emitted when a method or constructor signature in an interface or
/// object type lacks a return type annotation.
pub const MISSING_METHOD_RETURN_TYPE: DiagnosticCode = DiagnosticCode::new("BAMTS-C037");
/// Diagnostic emitted when a variable is read before it has been assigned.
pub const USED_BEFORE_ASSIGNED: DiagnosticCode = DiagnosticCode::new("BAMTS-C038");
/// Diagnostic emitted when a function overload signature has no implementation
/// immediately following it.
pub const FUNCTION_OVERLOAD_MISSING_IMPLEMENTATION: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C039");
/// Diagnostic emitted when a function or method overload implementation has a
/// different name than the preceding overload signature(s).
pub const FUNCTION_IMPLEMENTATION_WRONG_NAME: DiagnosticCode = DiagnosticCode::new("BAMTS-C049");
/// Diagnostic emitted when a constructor declaration has type parameters.
pub const CONSTRUCTOR_TYPE_PARAMETERS: DiagnosticCode = DiagnosticCode::new("BAMTS-C050");
/// Diagnostic emitted when a statement appears in an ambient context where
/// only declarations are allowed.
pub const STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C052");
/// Diagnostic emitted when a function call argument is not assignable to the
/// declared parameter type.
pub const ARGUMENT_NOT_ASSIGNABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C053");
/// Diagnostic emitted when the `null` literal or the `undefined` identifier is
/// used as an operand of an operator that rejects a nullable operand: the
/// arithmetic, bitwise, and relational operators, and `+` unless one side is
/// string-like. Corresponds to TypeScript's TS18050.
pub const VALUE_CANNOT_BE_USED_HERE: DiagnosticCode = DiagnosticCode::new("BAMTS-C086");
/// Diagnostic emitted when a global declaration in a script conflicts with a
/// built-in global identifier (`globalThis` or `undefined`). Corresponds to
/// TypeScript's TS2397.
pub const DECLARATION_CONFLICTS_WITH_BUILTIN_GLOBAL: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C087");
/// Diagnostic emitted when a qualified name references a member that exists in
/// a namespace's local scope but is not exported. Corresponds to TypeScript's
/// TS2694.
pub const NAMESPACE_NO_EXPORTED_MEMBER: DiagnosticCode = DiagnosticCode::new("BAMTS-C088");
/// Diagnostic emitted when a value reference resolves to a name that is a
/// known lib-gated global not included in the active lib set. Corresponds to
/// TypeScript's TS2583.
pub const CANNOT_FIND_NAME_LIB_GATED: DiagnosticCode = DiagnosticCode::new("BAMTS-C089");
/// Diagnostic emitted when the number of arguments in a call does not match
/// the callable's parameter count.
pub const ARGUMENT_COUNT_MISMATCH: DiagnosticCode = DiagnosticCode::new("BAMTS-C054");
/// Diagnostic emitted when a property access names a member that does not exist
/// on the object's apparent type.
pub const PROPERTY_DOES_NOT_EXIST: DiagnosticCode = DiagnosticCode::new("BAMTS-C057");
/// Diagnostic emitted when an expression with no call signatures is invoked.
pub const EXPRESSION_NOT_CALLABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C055");
/// Diagnostic emitted when an expression with no construct signatures is constructed.
pub const EXPRESSION_NOT_CONSTRUCTABLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C059");
/// Diagnostic emitted when a function declaration appears inside a block-like
/// scope in strict mode while targeting 'ES5'.
pub const FUNCTION_DECLARATION_IN_BLOCK_ES5_STRICT: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C040");
/// Diagnostic emitted when an import declaration introduces a name that is
/// already declared by a local value declaration.
pub const IMPORT_CONFLICTS_WITH_LOCAL: DiagnosticCode = DiagnosticCode::new("BAMTS-C041");
/// Diagnostic emitted when `new.target` is used outside the body of a function
/// declaration, function expression, or constructor.
pub const NEW_TARGET_OUTSIDE_FUNCTION: DiagnosticCode = DiagnosticCode::new("BAMTS-C044");
/// Diagnostic emitted when a function or class member body appears in an
/// ambient context.
pub const AMBIENT_IMPLEMENTATION: DiagnosticCode = DiagnosticCode::new("BAMTS-C046");
pub const SET_ACCESSOR_PARAMETER_INITIALIZER: DiagnosticCode = DiagnosticCode::new("BAMTS-C045");
/// Diagnostic emitted when a 'get' accessor has one or more parameters.
pub const GET_ACCESSOR_PARAMETERS: DiagnosticCode = DiagnosticCode::new("BAMTS-C047");
/// Diagnostic emitted when a 'get' accessor does not return a value.
pub const GET_ACCESSOR_NO_RETURN: DiagnosticCode = DiagnosticCode::new("BAMTS-C048");
/// Diagnostic emitted when a 'get' or 'set' accessor declares a 'this' parameter.
pub const ACCESSOR_THIS_PARAMETER: DiagnosticCode = DiagnosticCode::new("BAMTS-C058");
/// Diagnostic emitted when an assignment target refers to a readonly or getter-only property.
pub const ASSIGNMENT_TO_READONLY: DiagnosticCode = DiagnosticCode::new("BAMTS-C061");
/// Diagnostic emitted when direct member access violates a class member's declared accessibility.
pub const MEMBER_NOT_ACCESSIBLE: DiagnosticCode = DiagnosticCode::new("BAMTS-C063");
/// Diagnostic emitted when direct member access targets `null` or `undefined` under `strictNullChecks`.
pub const STRICT_NULL_MEMBER_ACCESS: DiagnosticCode = DiagnosticCode::new("BAMTS-C062");
/// Diagnostic emitted when an assignment target resolves to a `const` variable.
pub const ASSIGNMENT_TO_CONST: DiagnosticCode = DiagnosticCode::new("BAMTS-C060");
/// Diagnostic emitted when an indexed access type uses a key that does not exist on the object type.
pub const INVALID_INDEXED_ACCESS_KEY: DiagnosticCode = DiagnosticCode::new("BAMTS-C064");
/// Diagnostic emitted when a `for...of` operand is not iterable.
pub const FOR_OF_ITERABLE_REQUIRED: DiagnosticCode = DiagnosticCode::new("BAMTS-C065");
/// Diagnostic emitted when a `new` expression selects an abstract construct signature.
pub const ABSTRACT_CONSTRUCTOR: DiagnosticCode = DiagnosticCode::new("BAMTS-C066");
/// Diagnostic emitted for an explicit property that no viable fresh-object target admits.
pub const EXCESS_PROPERTY: DiagnosticCode = DiagnosticCode::new("BAMTS-C067");
const PROPERTY_NOT_INITIALIZED_MESSAGE: &str =
    "Property has no initializer and is not definitely assigned in the constructor.";
const ASSIGNMENT_TO_FUNCTION_MESSAGE: &str = "Cannot assign to a function.";
const ASSIGNMENT_TO_NAMESPACE_MESSAGE: &str = "Cannot assign to a namespace.";
const WITH_STATEMENT_NOT_ALLOWED_MESSAGE: &str =
    "The 'with' statement is not allowed in this context.";
const FOR_IN_LEFT_HAND_SIDE_INVALID_MESSAGE: &str =
    "The left-hand side of a 'for...in' statement must be a variable or a property access.";
const USING_DECLARATION_IN_FOR_IN_MESSAGE: &str =
    "The left-hand side of a 'for...in' statement cannot be a 'using' declaration.";
const AWAIT_USING_DECLARATION_IN_FOR_IN_MESSAGE: &str =
    "The left-hand side of a 'for...in' statement cannot be an 'await using' declaration.";
const MIXED_EXPORT_ASSIGNMENT_MESSAGE: &str =
    "An export assignment cannot be used with other exported elements.";
const PARAMETER_DECORATOR_NOT_SUPPORTED_MESSAGE: &str = "Parameter decorators are not supported.";
const CONSTRUCTOR_DECORATOR_NOT_SUPPORTED_MESSAGE: &str =
    "Constructor decorators are not supported.";
const USING_DECLARATION_BINDING_PATTERN_MESSAGE: &str =
    "'using' declarations may not have binding patterns.";
const USING_DECLARATION_MISSING_INITIALIZER_MESSAGE: &str =
    "'using' declarations must be initialized.";
const INVALID_ASSIGNMENT_TARGET_MESSAGE: &str =
    "The left-hand side of an assignment expression must be a variable or a property access.";
const USED_BEFORE_ASSIGNED_MESSAGE: &str = "Variable is used before being assigned.";
const FUNCTION_OVERLOAD_MISSING_IMPLEMENTATION_MESSAGE: &str =
    "Function implementation is missing or not immediately following its declaration.";
const FUNCTION_IMPLEMENTATION_WRONG_NAME_MESSAGE: &str =
    "Function implementation name does not match overload signature.";
const CONSTRUCTOR_TYPE_PARAMETERS_MESSAGE: &str =
    "Type parameters cannot appear on a constructor declaration.";
const STATEMENT_NOT_ALLOWED_IN_AMBIENT_CONTEXT_MESSAGE: &str =
    "Statements are not allowed in ambient contexts.";
const FUNCTION_DECLARATION_IN_BLOCK_ES5_STRICT_MESSAGE: &str =
    "Function declarations are not allowed inside blocks in strict mode when targeting 'ES5'.";
const IMPORT_CONFLICTS_WITH_LOCAL_MESSAGE: &str =
    "Import declaration conflicts with a local declaration.";
const NEW_TARGET_OUTSIDE_FUNCTION_MESSAGE: &str = "Meta-property 'new.target' is only allowed in the body of a function declaration, function expression, or constructor.";
const AMBIENT_IMPLEMENTATION_MESSAGE: &str =
    "An implementation cannot be declared in ambient contexts.";
const SET_ACCESSOR_PARAMETER_INITIALIZER_MESSAGE: &str =
    "A 'set' accessor parameter cannot have an initializer.";
const GET_ACCESSOR_PARAMETERS_MESSAGE: &str = "A 'get' accessor cannot have parameters.";
const GET_ACCESSOR_NO_RETURN_MESSAGE: &str = "A 'get' accessor must return a value.";
const ACCESSOR_THIS_PARAMETER_MESSAGE: &str =
    "A 'get' or 'set' accessor cannot declare a 'this' parameter.";
pub(crate) const JSX_INTRINSIC_ELEMENT_NOT_FOUND_MESSAGE: &str =
    "Property does not exist on type 'JSX.IntrinsicElements'";
pub(crate) const JSX_ELEMENT_TYPE_NOT_CALLABLE_MESSAGE: &str =
    "JSX element type is neither a construct nor a call signature.";
pub(crate) const JSX_ATTRIBUTES_NOT_ASSIGNABLE_MESSAGE: &str =
    "JSX attributes are not assignable to the element's props type.";
const MISSING_METHOD_RETURN_TYPE_MESSAGE: &str =
    "Method signature lacks return-type annotation and implicitly has an 'any' return type.";
pub(crate) const BARE_SUPER_EXPRESSION_MESSAGE: &str =
    "'super' must be followed by an argument list or member access.";
pub(crate) const SUPER_REFERENCE_NON_DERIVED_MESSAGE: &str =
    "'super' can only be referenced in a derived class.";
pub(crate) const SUPER_CALL_OUTSIDE_CONSTRUCTOR_MESSAGE: &str = "Super calls are not permitted outside constructors or in nested functions inside constructors.";
pub(crate) const SUPER_BEFORE_THIS_MESSAGE: &str =
    "'super' must be called before accessing 'this' in the constructor of a derived class.";
pub(crate) const SUPER_BEFORE_SUPER_PROPERTY_MESSAGE: &str = "'super' must be called before accessing a property of 'super' in the constructor of a derived class.";
pub(crate) const SUPER_CALL_IN_CONSTRUCTOR_ARGUMENTS_MESSAGE: &str =
    "'super' cannot be referenced in constructor arguments.";
const DERIVED_CONSTRUCTOR_MISSING_SUPER_MESSAGE: &str =
    "Constructors for derived classes must contain a 'super' call.";
const ABSTRACT_CONSTRUCTOR_MESSAGE: &str = "Cannot create an instance of an abstract class.";
const EXCESS_PROPERTY_MESSAGE: &str = "Object literal may only specify known properties.";
const ARGUMENT_NOT_ASSIGNABLE_MESSAGE: &str = "Argument type is not assignable to parameter type.";
pub(crate) const VALUE_CANNOT_BE_USED_HERE_MESSAGE: &str = "The value cannot be used here.";
const ARGUMENT_COUNT_MISMATCH_MESSAGE: &str =
    "Supplied arguments do not match the expected parameter count.";
const PROPERTY_DOES_NOT_EXIST_MESSAGE: &str = "Property does not exist on this type.";
const EXPRESSION_NOT_CALLABLE_MESSAGE: &str = "This expression is not callable.";
const EXPRESSION_NOT_CONSTRUCTABLE_MESSAGE: &str = "This expression is not constructable.";
const ASSIGNMENT_TO_READONLY_MESSAGE: &str = "Cannot assign to a readonly or getter-only property.";
const MEMBER_NOT_ACCESSIBLE_MESSAGE: &str = "Property is not accessible in this context.";
const STRICT_NULL_MEMBER_ACCESS_MESSAGE: &str = "Object is possibly 'null' or 'undefined'.";
const ASSIGNMENT_TO_CONST_MESSAGE: &str = "Cannot assign to a constant.";
const INVALID_INDEXED_ACCESS_KEY_MESSAGE: &str =
    "Type cannot be used to index the object type; the key does not match any property.";
const FOR_OF_ITERABLE_REQUIRED_MESSAGE: &str =
    "Type is not iterable; a 'for...of' statement requires an iterable value.";

/// Diagnostic emitted when a cooperative cancellation request interrupts a
/// checker pass. This is the diagnostic boundary for [`CheckCancelled`] errors
/// that propagate out of `_with_cancel` entry points and must be mapped into a
/// diagnostic stream at frontend/program/lower boundaries.
pub const CANCELLATION_REQUESTED: DiagnosticCode = DiagnosticCode::new("BAMTS-C069");
const CANCELLATION_REQUESTED_MESSAGE: &str = "Compilation was cancelled before completing.";
/// Diagnostic emitted when `@ts-expect-error` suppresses no diagnostic.
pub const UNUSED_EXPECT_ERROR: DiagnosticCode = DiagnosticCode::new("BAMTS-C070");
const UNUSED_EXPECT_ERROR_MESSAGE: &str = "Unused '@ts-expect-error' directive.";
/// Diagnostic emitted when a type parameter's default resolves through itself.
pub const TYPE_PARAMETER_CIRCULAR_DEFAULT: DiagnosticCode = DiagnosticCode::new("BAMTS-C071");
const TYPE_PARAMETER_CIRCULAR_DEFAULT_MESSAGE: &str = "Type parameter has a circular default.";
/// Diagnostic emitted when a type alias expands directly or mutually to itself.
pub const TYPE_ALIAS_CIRCULAR: DiagnosticCode = DiagnosticCode::new("BAMTS-C072");
const TYPE_ALIAS_CIRCULAR_MESSAGE: &str = "Type alias circularly references itself.";
/// Diagnostic emitted when a parameter property appears outside a constructor
/// implementation.
pub const PARAMETER_PROPERTY_ONLY_IN_CONSTRUCTOR: DiagnosticCode =
    DiagnosticCode::new("BAMTS-C080");
const PARAMETER_PROPERTY_ONLY_IN_CONSTRUCTOR_MESSAGE: &str =
    "A parameter property is only allowed in a constructor implementation.";
/// Diagnostic emitted when a function or method whose declared return type is
/// a value type completes without returning a value.
pub const NON_VOID_FUNCTION_MUST_RETURN: DiagnosticCode = DiagnosticCode::new("BAMTS-C081");
const NON_VOID_FUNCTION_MUST_RETURN_MESSAGE: &str =
    "A function whose declared type is neither 'undefined', 'void', nor 'any' must return a value.";
/// Diagnostic emitted when a type annotation is nested deeper than the
/// checker's resolution budget. Mirrors the parser's `BAMTS-P010`
/// `NESTING_TOO_DEEP` guard so pathological inputs fail typed instead of
/// overflowing the native call stack.
pub const TYPE_NESTING_TOO_DEEP: DiagnosticCode = DiagnosticCode::new("BAMTS-C082");
const TYPE_NESTING_TOO_DEEP_MESSAGE: &str =
    "This type is nested too deeply to resolve; the checker depth budget was exceeded.";
/// One cooperative checker invocation was cancelled before completing.
///
/// The `_with_cancel` entry points return `Result<Recovered<T>, CheckCancelled>`
/// so callers can distinguish cancellation from a completed (possibly
/// diagnostic-laden) product. At boundaries that only carry diagnostics
/// (frontend, program, lower), convert with [`CheckCancelled::to_diagnostic`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckCancelled(Cancelled);

impl CheckCancelled {
    /// Creates the cancellation error from the raw signal.
    #[must_use]
    pub const fn new(cancelled: Cancelled) -> Self {
        Self(cancelled)
    }

    /// Returns a cancellation diagnostic anchored at `source_id` with a
    /// zero-width range, for mapping into a diagnostic stream at boundaries
    /// that do not carry `Result`.
    #[must_use]
    pub fn to_diagnostic(&self, source_id: SourceId) -> Diagnostic {
        Diagnostic::error(
            CANCELLATION_REQUESTED,
            source_id,
            TextRange::new(Utf16Pos::ZERO, Utf16Pos::ZERO).expect("zero-width range is valid"),
            CANCELLATION_REQUESTED_MESSAGE,
        )
    }
}

impl From<Cancelled> for CheckCancelled {
    fn from(cancelled: Cancelled) -> Self {
        Self(cancelled)
    }
}

impl From<CheckCancelled> for Cancelled {
    fn from(error: CheckCancelled) -> Self {
        error.0
    }
}

impl fmt::Display for CheckCancelled {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("checker operation cancelled")
    }
}

impl Error for CheckCancelled {}

/// Compact identity for one allocated object literal and its aliases.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObjectId(u32);

/// Source-qualified syntax identity used by cross-file facts.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeKey {
    pub source_id: SourceId,
    pub node_id: NodeId,
}

/// One checker-derived condition consumed by a semantic rule.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SemanticHazard {
    UncheckedIndexRead,
    ExplicitUndefinedOptional,
    DetachedMethod,
    DivergentAccessor,
    ReadonlyAliasMutation,
    FewerCallbackParameters,
    ValueReturnedToVoid,
    OpenObjectKeys,
    IndexSignatureDotAccess,
    ImplicitAny,
    UncheckedAssertion,
    DeclarationInferenceDependency,
    TypeImportedAsValue,
    TypeReexportedAsValue,
    UncheckedSideEffectImport,
    InteropDependentDefaultImport,
    CjsEsmNamedExportMismatch,
    VirtualCallInConstructor,
    InitializedFieldShadowsAccessor,
    ImplicitOverride,
    NumericEnumNumber,
    NumericEnumReverseLookup,
    NonExhaustiveSwitch,
    InvalidNumberFormatting,
    NumericKeyOrder,
    JsonStringifyUnserializable,
    UncheckedJsonParse,
    NumericDefaultSort,
    LooseEqualityCoercion,
    ObjectToPrimitive,
    SymbolInterpolation,
    UnsafeToStringTag,
    UninitializedFieldShadowsAccessor,
}

/// Immutable evidence for one semantic lint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HazardFact {
    pub hazard: SemanticHazard,
    pub range: TextRange,
    pub note: Option<Box<str>>,
}

/// Frozen checker facts. Rule implementations only query this product.
#[derive(Clone, Debug, Default)]
pub struct AnalysisFacts {
    hazards: Vec<HazardFact>,
    index: HashSet<(SemanticHazard, TextRange)>,
}

impl AnalysisFacts {
    #[must_use]
    pub fn hazards(&self) -> &[HazardFact] {
        &self.hazards
    }

    pub(crate) fn push(&mut self, fact: HazardFact) {
        if self.index.insert((fact.hazard, fact.range)) {
            self.hazards.push(fact);
        }
    }

    pub(crate) fn extend(&mut self, facts: impl IntoIterator<Item = HazardFact>) {
        for fact in facts {
            self.push(fact);
        }
    }
}

/// Analyzes one source with the default lint profile.
#[must_use]
pub fn check(source_file: &Recovered<SourceFile>) -> Recovered<SemanticModel> {
    check_source(source_file.product())
}

/// Analyzes one source using an already-resolved lint table.
#[must_use]
pub fn check_with_lints(
    source_file: &Recovered<SourceFile>,
    levels: &LintTable,
) -> Recovered<SemanticModel> {
    check_source_with_lints(source_file.product(), levels)
}

/// Analyzes one source with the default lint profile, borrowing an existing product.
#[must_use]
pub fn check_source(source_file: &SourceFile) -> Recovered<SemanticModel> {
    check_source_with_lints(source_file, &LintTable::new(LintProfile::Default))
}

/// Analyzes one source using an already-resolved lint table, borrowing an existing product.
#[must_use]
pub fn check_source_with_lints(
    source_file: &SourceFile,
    levels: &LintTable,
) -> Recovered<SemanticModel> {
    check_source_with_lints_with_cancel(source_file, levels, CancellationToken::new())
        .expect("fresh token is never cancelled")
}

/// Analyzes one source using an already-resolved lint table, borrowing an
/// existing product. Fails early with [`CheckCancelled`] when `cancel` is
/// triggered during binding, fact collection, or semantic analysis.
pub fn check_source_with_lints_with_cancel(
    source_file: &SourceFile,
    levels: &LintTable,
    cancel: CancellationToken,
) -> Result<Recovered<SemanticModel>, CheckCancelled> {
    let _ = (
        bind_source_with_cancel,
        bind_source_with_environment_and_cancel,
        bind_source_with_environment_and_imports_with_cancel,
    );
    cancel.check()?;
    Binder::clear_pending_variance_state();
    let bind_res = Binder::bind_source_with_variance_and_cancel(source_file, cancel.clone());
    Binder::clear_pending_variance_state();
    let (mut model, mut diagnostics) = bind_res?;
    variance_recovery::recover_single_source_variance_diagnostics(
        source_file,
        &model,
        &mut diagnostics,
        cancel.clone(),
    )?;
    model.replace_facts(crate::rules::semantic::collect_facts(source_file, &model));
    diagnostics.extend(analyze_warnings(source_file, levels));
    diagnostics.extend(crate::rules::analyze_semantic(
        source_file,
        &model,
        None,
        levels,
    ));
    Ok(Recovered::new(model, diagnostics))
}

/// One resolved module edge supplied by the project loader.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ResolvedModuleEdge {
    pub from: SourceId,
    pub specifier: NodeId,
    pub to: SourceId,
}

/// Borrowed input for a linked multi-file checker run.
#[derive(Clone, Copy)]
pub struct ProgramCheckInput<'a> {
    pub files: &'a [Recovered<SourceFile>],
    pub edges: &'a [ResolvedModuleEdge],
}

/// Checker environment selected by the project's module compiler option.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct ProgramCheckOptions {
    commonjs: bool,
    strict_null_checks: bool,
    no_implicit_any: bool,
    strict_property_initialization: bool,
    /// Whether `alwaysStrict` is enabled: every source file is treated as if
    /// it begins with the "use strict" directive.
    always_strict: bool,
    /// Whether `noEmitHelpers` is enabled: emit references downleveling
    /// helpers without emitting their definitions.
    no_emit_helpers: bool,
    remove_comments: bool,
    /// ECMAScript target — drives lib derivation and downleveling decisions.
    target: crate::emitter::ScriptTarget,
    /// Active lib set — controls which intrinsic globals are installed.
    /// When empty (no explicit lib and no target), all globals are installed
    /// to preserve the pre-lib-scoping behavior.
    libs: LibSet,
    check_js: bool,
    /// Report an unused import binding with TS6133.
    no_unused_locals: bool,
    /// The JSX emit mode, for the classic factory read exemption.
    jsx: Option<crate::source::JsxEmit>,
    /// Report an unused parameter with TS6133.
    no_unused_parameters: bool,
    /// A custom classic JSX factory, fragment factory, or react namespace is configured.
    jsx_custom_factory: bool,
}

impl ProgramCheckOptions {
    #[must_use]
    pub const fn standard() -> Self {
        Self {
            commonjs: false,
            strict_null_checks: false,
            no_implicit_any: false,
            strict_property_initialization: false,
            always_strict: false,
            no_emit_helpers: false,
            remove_comments: false,
            target: crate::emitter::ScriptTarget::EsNext,
            libs: LibSet::ALL,
            check_js: false,
            no_unused_locals: false,
            no_unused_parameters: false,
            jsx: None,
            jsx_custom_factory: false,
        }
    }

    #[must_use]
    pub const fn commonjs() -> Self {
        Self {
            commonjs: true,
            strict_null_checks: false,
            no_implicit_any: false,
            strict_property_initialization: false,
            always_strict: false,
            no_emit_helpers: false,
            remove_comments: false,
            target: crate::emitter::ScriptTarget::EsNext,
            libs: LibSet::ALL,
            check_js: false,
            no_unused_locals: false,
            no_unused_parameters: false,
            jsx: None,
            jsx_custom_factory: false,
        }
    }

    /// Applies the `strict` master switch to every modeled member option.
    /// Call this before any explicit `with_*` member override, matching
    /// tsconfig resolution where an explicit member value wins over `strict`.
    #[must_use]
    pub const fn with_strict(mut self, value: bool) -> Self {
        self.strict_null_checks = value;
        self.no_implicit_any = value;
        self.strict_property_initialization = value;
        self.always_strict = value;
        self
    }

    #[must_use]
    pub const fn with_strict_null_checks(mut self, value: bool) -> Self {
        self.strict_null_checks = value;
        self
    }

    #[must_use]
    pub const fn with_no_implicit_any(mut self, value: bool) -> Self {
        self.no_implicit_any = value;
        self
    }

    #[must_use]
    pub const fn with_strict_property_initialization(mut self, value: bool) -> Self {
        self.strict_property_initialization = value;
        self
    }

    #[must_use]
    pub const fn with_always_strict(mut self, value: bool) -> Self {
        self.always_strict = value;
        self
    }

    /// Sets whether emit omits helper definitions (`noEmitHelpers`).
    #[must_use]
    pub const fn with_no_emit_helpers(mut self, value: bool) -> Self {
        self.no_emit_helpers = value;
        self
    }

    /// Whether emit omits helper definitions (`noEmitHelpers`).
    #[must_use]
    pub const fn no_emit_helpers(&self) -> bool {
        self.no_emit_helpers
    }

    #[must_use]
    pub const fn with_remove_comments(mut self, value: bool) -> Self {
        self.remove_comments = value;
        self
    }

    #[must_use]
    pub const fn remove_comments(&self) -> bool {
        self.remove_comments
    }

    /// Sets the target from a string (e.g. `"es5"`, `"es2020"`) and derives
    /// its default lib set. `None` selects the default target; an
    /// unrecognized name leaves the options unchanged.
    #[must_use]
    pub fn with_target(self, target: Option<&str>) -> Self {
        let parsed = match target {
            Some(name) => crate::emitter::parse_target(name),
            None => Some(crate::emitter::ScriptTarget::default()),
        };
        match parsed {
            Some(target) => self.with_script_target(target),
            None => self,
        }
    }

    /// Sets the target directly from a [`ScriptTarget`] and derives the
    /// default lib set.
    #[must_use]
    pub const fn with_script_target(mut self, target: crate::emitter::ScriptTarget) -> Self {
        self.target = target;
        self.libs = LibSet::default_for_target(target);
        self
    }

    /// Sets an explicit lib set, overriding any target-derived default.
    #[must_use]
    pub(crate) const fn with_libs(mut self, libs: LibSet) -> Self {
        self.libs = libs;
        self
    }

    #[must_use]
    pub const fn with_check_js(mut self, value: bool) -> Self {
        self.check_js = value;
        self
    }

    #[must_use]
    pub const fn with_no_unused_locals(mut self, value: bool) -> Self {
        self.no_unused_locals = value;
        self
    }

    #[must_use]
    pub const fn with_jsx(mut self, value: Option<crate::source::JsxEmit>) -> Self {
        self.jsx = value;
        self
    }

    #[must_use]
    pub const fn with_jsx_custom_factory(mut self, value: bool) -> Self {
        self.jsx_custom_factory = value;
        self
    }

    #[must_use]
    pub const fn with_no_unused_parameters(mut self, value: bool) -> Self {
        self.no_unused_parameters = value;
        self
    }

    #[must_use]
    pub const fn strict_null_checks(&self) -> bool {
        self.strict_null_checks
    }

    #[must_use]
    pub const fn no_implicit_any(&self) -> bool {
        self.no_implicit_any
    }

    #[must_use]
    pub const fn strict_property_initialization(&self) -> bool {
        self.strict_property_initialization
    }

    #[must_use]
    pub const fn always_strict(&self) -> bool {
        self.always_strict
    }

    #[must_use]
    pub const fn is_commonjs(&self) -> bool {
        self.commonjs
    }

    /// Whether the compilation target is ES5 or earlier, which forbids
    /// function declarations inside blocks in strict mode.
    #[must_use]
    pub const fn es5(&self) -> bool {
        (self.target as u8) <= (crate::emitter::ScriptTarget::Es5 as u8)
    }

    #[must_use]
    pub const fn target(&self) -> crate::emitter::ScriptTarget {
        self.target
    }

    #[must_use]
    pub const fn check_js(&self) -> bool {
        self.check_js
    }

    #[must_use]
    pub const fn no_unused_locals(&self) -> bool {
        self.no_unused_locals
    }

    #[must_use]
    pub const fn jsx(&self) -> Option<crate::source::JsxEmit> {
        self.jsx
    }

    #[must_use]
    pub const fn jsx_custom_factory(&self) -> bool {
        self.jsx_custom_factory
    }

    #[must_use]
    pub const fn no_unused_parameters(&self) -> bool {
        self.no_unused_parameters
    }

    const fn environment(self) -> GlobalEnvironment {
        if self.commonjs {
            GlobalEnvironment::commonjs(self.libs)
        } else {
            GlobalEnvironment::standard(self.libs)
        }
    }
}

/// Immutable linked checker product.
#[derive(Clone, Debug)]
pub struct ProgramSemanticModel {
    files: BTreeMap<SourceId, SemanticModel>,
    edges: Box<[ResolvedModuleEdge]>,
}

impl ProgramSemanticModel {
    #[must_use]
    pub fn file(&self, source_id: SourceId) -> Option<&SemanticModel> {
        self.files.get(&source_id)
    }

    /// Removes and returns the semantic model for `source_id`, if present.
    ///
    /// This is destructive: the model is moved out of the program map so callers
    /// can own it without cloning. A missing key returns `None`.
    #[must_use]
    pub fn remove_file(&mut self, source_id: SourceId) -> Option<SemanticModel> {
        self.files.remove(&source_id)
    }

    #[must_use]
    pub fn edges(&self) -> &[ResolvedModuleEdge] {
        &self.edges
    }
}

fn check_directive(comment: &str) -> Option<bool> {
    let body = comment.strip_prefix("//")?;
    let body = body.strip_prefix('/').unwrap_or(body).trim_start();
    for (directive, enabled) in [("@ts-check", true), ("@ts-nocheck", false)] {
        let Some(rest) = body.strip_prefix(directive) else {
            continue;
        };
        if rest.chars().next().is_none_or(char::is_whitespace) {
            return Some(enabled);
        }
    }
    None
}

fn semantic_diagnostics_enabled(source: &SourceFile, options: ProgramCheckOptions) -> bool {
    let mut enabled = !matches!(
        source.script_kind(),
        ScriptKind::JavaScript | ScriptKind::JavaScriptReact
    ) || options.check_js;
    for token in source.tokens() {
        match token.kind() {
            TokenKind::Whitespace | TokenKind::Shebang | TokenKind::BlockComment => {}
            TokenKind::LineComment => {
                let Some(text) = source.token_text(token) else {
                    continue;
                };
                if let Some(value) = check_directive(text) {
                    enabled = value;
                }
            }
            _ => break,
        }
    }
    enabled
}

fn sibling_script_models<'m>(
    files: &'m BTreeMap<SourceId, SemanticModel>,
    script_ids: &HashSet<SourceId>,
    self_id: SourceId,
) -> Vec<&'m SemanticModel> {
    files
        .iter()
        .filter_map(|(id, model)| {
            if *id != self_id && script_ids.contains(id) {
                Some(model)
            } else {
                None
            }
        })
        .collect()
}
/// Checks a set of loaded files after module resolution.
#[must_use]
pub fn check_program(
    input: ProgramCheckInput<'_>,
    levels: &LintTable,
) -> Recovered<ProgramSemanticModel> {
    check_program_with_options(input, levels, ProgramCheckOptions::standard())
}

/// Checks a set of loaded files using the environment selected by module options.
#[must_use]
pub fn check_program_with_options(
    input: ProgramCheckInput<'_>,
    levels: &LintTable,
    options: ProgramCheckOptions,
) -> Recovered<ProgramSemanticModel> {
    check_program_with_options_and_cancel(input, levels, options, CancellationToken::new())
        .expect("fresh token is never cancelled")
}

/// Checks a set of loaded files using the environment selected by module
/// options. Fails early with [`CheckCancelled`] when `cancel` is triggered
/// during any per-file binding pass, the fixed-point import-type iteration,
/// fact collection, or the final semantic analysis loop.
pub fn check_program_with_options_and_cancel(
    input: ProgramCheckInput<'_>,
    levels: &LintTable,
    options: ProgramCheckOptions,
    cancel: CancellationToken,
) -> Result<Recovered<ProgramSemanticModel>, CheckCancelled> {
    cancel.check()?;
    let source_ids: Vec<SourceId> = input
        .files
        .iter()
        .map(|recovered| recovered.product().source_id())
        .collect();
    let checked_sources = input
        .files
        .iter()
        .filter_map(|recovered| {
            let source = recovered.product();
            semantic_diagnostics_enabled(source, options).then_some(source.source_id())
        })
        .collect::<HashSet<_>>();
    let edge_targets: HashMap<_, _> = input
        .edges
        .iter()
        .map(|edge| ((edge.from, edge.specifier), edge.to))
        .collect();

    let script_ids: HashSet<SourceId> = input
        .files
        .iter()
        .filter(|recovered| !source_is_module(recovered.product()))
        .map(|recovered| recovered.product().source_id())
        .collect();
    let _program_origins_guard = Binder::enter_program_origins_scope();
    let mut files = BTreeMap::new();
    for recovered in input.files {
        cancel.check()?;
        let source = recovered.product();
        Binder::clear_pending_variance_state();
        let (model, _) = Binder::bind_source_with_environment_and_variance_with_cancel(
            source,
            options.environment(),
            source_is_module(source),
            options,
            cancel.clone(),
        )?;
        files.insert(source.source_id(), model);
    }

    let imports = collect_import_targets(input.files, &files, &edge_targets);
    let exports = collect_export_targets(input.files, &files, &edge_targets);
    let export_stars = collect_export_stars(input.files, &edge_targets);
    let direct_index = build_export_name_index(&exports);

    let source_by_id: HashMap<SourceId, &SourceFile> = input
        .files
        .iter()
        .map(|recovered| {
            let source = recovered.product();
            (source.source_id(), source)
        })
        .collect();
    type ImportSig = (Vec<(SymbolId, u128)>, Vec<u128>);
    let mut prev_imported: HashMap<SourceId, ImportSig> = HashMap::new();
    let worklist: Vec<SourceId> = source_ids.clone();
    for _ in 0..source_ids.len() {
        cancel.check()?;
        let mut member_cache: HashMap<SourceId, Vec<(EcmaString, TypeId)>> = HashMap::new();
        let mut fp_cache = Binder::new_fingerprint_cache();
        let mut rebound = Vec::new();
        for &source_id in &worklist {
            cancel.check()?;
            let Some(&source) = source_by_id.get(&source_id) else {
                continue;
            };
            let is_module = source_is_module(source);
            let tables = CrossFileImportTables {
                imports: &imports,
                exports: &exports,
                export_stars: &export_stars,
                files: &files,
                direct_index: &direct_index,
            };
            let imported =
                collect_imported_types_for_source(source_id, source, &tables, &mut member_cache);
            let sibling_scripts = if is_module {
                Vec::new()
            } else {
                sibling_script_models(&files, &script_ids, source_id)
            };
            if imported.is_empty() && sibling_scripts.is_empty() {
                continue;
            }
            let mut imported_sig = Vec::with_capacity(imported.len());
            for item in &imported {
                imported_sig.push((
                    item.symbol,
                    fp_cache.imported_binding_fingerprint(item, &cancel)?,
                ));
            }
            let mut sibling_sig = Vec::with_capacity(sibling_scripts.len());
            for &sibling in &sibling_scripts {
                sibling_sig.push(fp_cache.sibling_script_fingerprint(sibling, &cancel)?);
            }
            let sig = (imported_sig, sibling_sig);
            if prev_imported.get(&source_id) == Some(&sig) {
                continue;
            }
            prev_imported.insert(source_id, sig);
            let (model, _) =
                Binder::bind_source_with_environment_and_imports_and_variance_with_cancel(
                    source,
                    options.environment(),
                    is_module,
                    options,
                    &imported,
                    &sibling_scripts,
                    cancel.clone(),
                )?;
            rebound.push((source_id, model));
        }
        if rebound.is_empty() {
            break;
        }
        for (source_id, model) in rebound {
            Binder::evict_model_origins(files.get(&source_id));
            files.insert(source_id, model);
        }
    }

    let mut diagnostics = Vec::new();
    let mut final_files = BTreeMap::new();
    let mut member_cache: HashMap<SourceId, Vec<(EcmaString, TypeId)>> = HashMap::new();
    for recovered in input.files {
        cancel.check()?;
        let source = recovered.product();
        let source_id = source.source_id();
        let tables = CrossFileImportTables {
            imports: &imports,
            exports: &exports,
            export_stars: &export_stars,
            files: &files,
            direct_index: &direct_index,
        };
        let imported =
            collect_imported_types_for_source(source_id, source, &tables, &mut member_cache);
        let sibling_scripts = sibling_script_models(&files, &script_ids, source_id);
        let (mut model, mut core_diagnostics) =
            Binder::bind_source_with_environment_and_imports_and_variance_with_cancel(
                source,
                options.environment(),
                source_is_module(source),
                options,
                &imported,
                &sibling_scripts,
                cancel.clone(),
            )?;
        if checked_sources.contains(&source_id) {
            variance_recovery::recover_variance_swallowed_diagnostics(
                source,
                &model,
                &mut core_diagnostics,
                options.environment(),
                source_is_module(source),
                options,
                &imported,
                &sibling_scripts,
                cancel.clone(),
            )?;
        }
        model.replace_facts(crate::rules::semantic::collect_facts(source, &model));
        if checked_sources.contains(&source_id) {
            diagnostics.extend(core_diagnostics);
            diagnostics.extend(analyze_warnings(source, levels));
        }
        final_files.insert(source_id, model);
    }
    let mut files = final_files;

    crate::rules::semantic::collect_program_facts(input.files, input.edges, &mut files);
    let original_diagnostic_count = diagnostics.len();
    collect_imported_const_enum_facts(input.files, input.edges, &mut files, &mut diagnostics);
    let mut position = 0;
    diagnostics.retain(|diagnostic| {
        let keep = position < original_diagnostic_count
            || checked_sources.contains(&diagnostic.source_id());
        position += 1;
        keep
    });
    let program = ProgramSemanticModel {
        files,
        edges: input.edges.into(),
    };
    for recovered in input.files {
        cancel.check()?;
        let source = recovered.product();
        let model = program
            .file(source.source_id())
            .expect("program model contains every input source");
        if checked_sources.contains(&source.source_id()) {
            diagnostics.extend(crate::rules::analyze_semantic(
                source,
                model,
                Some(&program),
                levels,
            ));
        }
        if options.no_unused_locals() && checked_sources.contains(&source.source_id()) {
            diagnostics.extend(unused_imports::unused_import_diagnostics(
                source,
                model,
                unused_imports::UnusedImportOptions {
                    jsx: options.jsx(),
                    jsx_custom_factory: options.jsx_custom_factory(),
                },
            ));
        }
        if (options.no_unused_locals() || options.no_unused_parameters())
            && checked_sources.contains(&source.source_id())
        {
            let unused = unused_locals::unused_diagnostics(source, model);
            if options.no_unused_locals() {
                diagnostics.extend(unused.locals);
            }
            if options.no_unused_parameters() {
                diagnostics.extend(unused.params);
            }
        }
    }
    Ok(Recovered::new(program, diagnostics))
}

mod imports;
use self::imports::*;

mod variance_recovery;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod variance_tests;
