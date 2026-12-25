use super::*;

impl<'a> AstFactCollector<'a> {
    pub(super) fn visit_body(&mut self, body: Option<&FunctionBody>, in_constructor: bool) {
        match body {
            Some(FunctionBody::Block(block)) => {
                for statement in &block.data().statements {
                    self.visit_statement(statement, in_constructor);
                }
            }
            Some(FunctionBody::Expression(expression)) => {
                self.visit_expr(expression, in_constructor)
            }
            _ => {}
        }
    }

    pub(super) fn visit_class(&mut self, class: &ClassDeclaration) {
        let base = class
            .name
            .as_ref()
            .and_then(|name| self.classes.get(self.identifier(name).as_ref()))
            .and_then(|class| class.base.as_ref())
            .and_then(|base| self.classes.get(base))
            .cloned();
        let mut accessor_types = HashMap::new();
        let relations = TypeRelations::new(self.model.types());
        for member in &class.members {
            match member.data() {
                ClassMember::Constructor(constructor) => {
                    for statement in &constructor.body.data().statements {
                        self.visit_statement(statement, true);
                    }
                }
                ClassMember::Method(method) => {
                    if let Some(name) = self.property_name(&method.name) {
                        let implicit_override = base
                            .as_ref()
                            .is_some_and(|base| base.methods.contains(&name))
                            && !method.modifiers.is_override
                            && !method.modifiers.is_static
                            && method.modifiers.accessibility != Some(Accessibility::Private);
                        if matches!(
                            method.modifier,
                            PropertyModifier::Get | PropertyModifier::Set
                        ) {
                            let annotation =
                                if method.modifier == PropertyModifier::Get {
                                    method.function.return_type.as_ref()
                                } else {
                                    method.function.parameters.first().and_then(|parameter| {
                                        parameter.data().type_annotation.as_ref()
                                    })
                                };
                            let current = annotation
                                .and_then(|annotation| {
                                    self.model.resolved_type(annotation.data().type_node.id())
                                })
                                .unwrap_or_else(|| self.model.types().any());
                            let key = (method.modifiers.is_static, name);
                            if let Some(&previous) = accessor_types.get(&key)
                                && !relations.equivalent(previous, current)
                            {
                                self.push(SemanticHazard::DivergentAccessor, member.range());
                            }
                            accessor_types.insert(key, current);
                        }
                        if implicit_override {
                            self.push(SemanticHazard::ImplicitOverride, member.range());
                        }
                    }
                    self.visit_function(&method.function);
                }
                ClassMember::Property(property) => {
                    if let Some(name) = self.property_name(&property.name)
                        && base
                            .as_ref()
                            .is_some_and(|base| base.accessors.contains(&name))
                        && !property.modifiers.is_declare
                    {
                        self.push(
                            if property.initializer.is_some() {
                                SemanticHazard::InitializedFieldShadowsAccessor
                            } else {
                                SemanticHazard::UninitializedFieldShadowsAccessor
                            },
                            member.range(),
                        );
                    }
                    if let Some(initializer) = &property.initializer {
                        self.visit_expr(initializer, false);
                    }
                }
                ClassMember::AutoAccessor(accessor) => {
                    if let Some(initializer) = &accessor.initializer {
                        self.visit_expr(initializer, false);
                    }
                }
                ClassMember::StaticBlock(block) => self.visit_statements(&block.data().statements),
                _ => {}
            }
        }
    }

    pub(super) fn visit_switch(&mut self, range: TextRange, switch: &SwitchStatement) {
        let identifier = match switch.discriminant.data() {
            Expression::Identifier(identifier) => identifier,
            Expression::Member(MemberExpression { object, .. }) => {
                let Expression::Identifier(identifier) = object.data() else {
                    return;
                };
                identifier
            }
            _ => return,
        };
        let Some(type_name) = self
            .variable_types
            .get(self.identifier(identifier).as_ref())
            .cloned()
        else {
            return;
        };
        let Some(variant_count) = self.union_variants.get(&type_name).copied() else {
            return;
        };
        let covered = switch
            .cases
            .iter()
            .filter(|case| case.data().test.is_some())
            .count();
        if covered < variant_count && !switch.cases.iter().any(|case| case.data().test.is_none()) {
            self.push(SemanticHazard::NonExhaustiveSwitch, range);
        }
    }

    pub(super) fn visit_expr(&mut self, expression: &Expr, in_constructor: bool) {
        match expression.data() {
            Expression::As(assertion) => {
                self.push(SemanticHazard::UncheckedAssertion, expression.range());
                if let Expression::Call(call) = assertion.expression.data()
                    && self.is_object_keys_call(call)
                    && assertion
                        .type_node
                        .as_deref()
                        .is_some_and(Self::type_is_keyof_array)
                {
                    self.push(SemanticHazard::OpenObjectKeys, expression.range());
                }
                self.visit_expr(&assertion.expression, in_constructor);
            }
            Expression::TypeAssertion(assertion) => {
                self.push(SemanticHazard::UncheckedAssertion, expression.range());
                self.visit_expr(&assertion.expression, in_constructor);
            }
            Expression::Member(member) => {
                self.visit_member(expression.range(), member);
                self.visit_expr(&member.object, in_constructor);
                if let MemberProperty::Computed(property) = &member.property {
                    self.visit_expr(property, in_constructor);
                }
            }
            Expression::Call(call) => {
                self.visit_call(expression.range(), call, in_constructor);
                self.visit_expr(&call.callee, in_constructor);
                for argument in &call.arguments {
                    let argument = match argument {
                        CallArgument::Expression(argument) => argument,
                        CallArgument::Spread(spread) => &spread.argument,
                        CallArgument::Missing(_) => continue,
                    };
                    if let Expression::Identifier(identifier) = argument.data() {
                        let name = self.identifier(identifier).into_owned();
                        self.readonly_aliases.remove(name.as_str());
                    }
                    self.visit_expr(argument, in_constructor);
                }
            }
            Expression::Binary(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) {
                    self.push(SemanticHazard::LooseEqualityCoercion, expression.range());
                }
                if binary.operator == BinaryOperator::Add
                    && (self.is_object_create_call(&binary.left)
                        || self.is_object_create_call(&binary.right))
                {
                    self.push(SemanticHazard::ObjectToPrimitive, expression.range());
                }
                self.visit_expr(&binary.left, in_constructor);
                self.visit_expr(&binary.right, in_constructor);
            }
            Expression::Template(template) => {
                for interpolation in &template.expressions {
                    if self.is_symbol_call(interpolation) {
                        self.push(SemanticHazard::SymbolInterpolation, interpolation.range());
                    }
                    self.visit_expr(interpolation, in_constructor);
                }
            }
            Expression::Object(object) => {
                for member in &object.members {
                    if let ObjectMember::Property(property) = member.data() {
                        if self.is_to_string_tag(&property.name)
                            && !matches!(
                                property.value.data(),
                                Expression::Literal(Literal::String(_))
                            )
                        {
                            self.push(SemanticHazard::UnsafeToStringTag, member.range());
                        }
                        self.visit_expr(&property.value, in_constructor);
                    }
                }
            }
            Expression::Array(array) => {
                for element in &array.elements {
                    match element {
                        ArrayElement::Expression(element) => {
                            self.visit_expr(element, in_constructor)
                        }
                        ArrayElement::Spread(spread) => {
                            self.visit_expr(&spread.argument, in_constructor)
                        }
                        _ => {}
                    }
                }
            }
            Expression::Function(function) => self.visit_function(&function.function),
            Expression::Arrow(arrow) => {
                for parameter in &arrow.parameters {
                    if parameter.data().type_annotation.is_none() {
                        self.push(SemanticHazard::ImplicitAny, parameter.range());
                    }
                }
                self.visit_body(Some(&arrow.body), false);
            }
            Expression::Class(class) => self.visit_class(&class.class),
            Expression::Logical(logical) => {
                self.visit_expr(&logical.left, in_constructor);
                self.visit_expr(&logical.right, in_constructor);
            }
            Expression::Conditional(conditional) => {
                self.visit_expr(&conditional.test, in_constructor);
                self.visit_expr(&conditional.consequent, in_constructor);
                self.visit_expr(&conditional.alternate, in_constructor);
            }
            Expression::Update(update) => {
                self.visit_assignment_target(&update.argument, in_constructor)
            }
            Expression::Assignment(assignment) => {
                if let AssignmentTarget::Member(member) = assignment.left.data()
                    && let Expression::Identifier(identifier) = member.object.data()
                    && self
                        .readonly_aliases
                        .contains(self.identifier(identifier).as_ref())
                {
                    self.push(SemanticHazard::ReadonlyAliasMutation, expression.range());
                }
                self.visit_assignment_target(&assignment.left, in_constructor);
                self.visit_expr(&assignment.right, in_constructor);
            }
            Expression::Sequence(sequence) => {
                for expression in &sequence.expressions {
                    self.visit_expr(expression, in_constructor);
                }
            }
            Expression::Parenthesized(inner) => self.visit_expr(inner, in_constructor),
            Expression::Satisfies(assertion) => {
                self.visit_expr(&assertion.expression, in_constructor)
            }
            Expression::NonNull(assertion) => {
                self.visit_expr(&assertion.expression, in_constructor)
            }
            Expression::Await(await_expression) => {
                self.visit_expr(&await_expression.argument, in_constructor)
            }
            Expression::Yield(yield_expression) => {
                if let Some(argument) = &yield_expression.argument {
                    self.visit_expr(argument, in_constructor);
                }
            }
            Expression::Unary(unary) => self.visit_expr(&unary.argument, in_constructor),
            Expression::New(call) => {
                self.visit_expr(&call.callee, in_constructor);
                for argument in &call.arguments {
                    if let CallArgument::Expression(argument) = argument {
                        self.visit_expr(argument, in_constructor);
                    }
                }
            }
            Expression::TaggedTemplate(tagged) => {
                self.visit_expr(&tagged.tag, in_constructor);
                for expression in &tagged.template.expressions {
                    self.visit_expr(expression, in_constructor);
                }
            }
            Expression::Import(import) => {
                self.visit_expr(&import.source, in_constructor);
                if let Some(options) = &import.options {
                    self.visit_expr(options, in_constructor);
                }
            }
            _ => {}
        }
    }

    pub(super) fn visit_assignment_target(
        &mut self,
        target: &AssignmentTargetNode,
        in_constructor: bool,
    ) {
        match target.data() {
            AssignmentTarget::Member(member) => {
                self.visit_expr(&member.object, in_constructor);
                if let MemberProperty::Computed(property) = &member.property {
                    self.visit_expr(property, in_constructor);
                }
            }
            AssignmentTarget::Object(object) => {
                for property in &object.properties {
                    self.visit_assignment_target(&property.target, in_constructor);
                    if let Some(initializer) = &property.initializer {
                        self.visit_expr(initializer, in_constructor);
                    }
                }
            }
            AssignmentTarget::Array(array) => {
                for element in &array.elements {
                    if let AssignmentArrayElement::Target(target) = element {
                        self.visit_assignment_target(target, in_constructor);
                    }
                }
            }
            AssignmentTarget::Identifier(_) | AssignmentTarget::Missing(_) => {}
            AssignmentTarget::Invalid(operand) => {
                self.visit_expr(operand, in_constructor);
            }
        }
    }

    pub(super) fn visit_member(&mut self, range: TextRange, member: &MemberExpression) {
        let Expression::Identifier(object) = member.object.data() else {
            return;
        };
        let object_name = self.identifier(object).into_owned();
        if self
            .variable_types
            .get(&object_name)
            .is_some_and(|ty| self.index_signature_types.contains(ty))
        {
            self.push(
                if matches!(member.property, MemberProperty::Computed(_)) {
                    SemanticHazard::UncheckedIndexRead
                } else {
                    SemanticHazard::IndexSignatureDotAccess
                },
                range,
            );
        }
        if self.numeric_enums.contains(&object_name)
            && matches!(member.property, MemberProperty::Computed(_))
        {
            self.push(SemanticHazard::NumericEnumReverseLookup, range);
        }
    }

    pub(super) fn visit_call(
        &mut self,
        range: TextRange,
        call: &CallExpression,
        in_constructor: bool,
    ) {
        let Expression::Member(member) = call.callee.data() else {
            return;
        };
        let Some(method) = self.member_name(member) else {
            return;
        };
        if in_constructor
            && matches!(member.object.data(), Expression::This)
            && method != "constructor"
        {
            self.push(SemanticHazard::VirtualCallInConstructor, range);
        }
        if self.is_global_identifier(&member.object, "Object")
            && method == "keys"
            && call.arguments.first().is_some_and(|argument| {
                let CallArgument::Expression(argument) = argument else {
                    return false;
                };
                let Expression::Object(object) = argument.data() else {
                    return false;
                };
                object.members.iter().any(|member| {
                    let ObjectMember::Property(property) = member.data() else {
                        return false;
                    };
                    match &property.name {
                        PropertyName::Number(_) => true,
                        PropertyName::String(string) => self
                            .source
                            .token_text(string.data().token())
                            .unwrap_or("")
                            .trim_matches(['"', '\''])
                            .parse::<u32>()
                            .is_ok(),
                        _ => false,
                    }
                })
            })
            && !self.sorted_object_keys.contains(&range)
        {
            self.push(SemanticHazard::NumericKeyOrder, range);
        }
        if self.is_global_identifier(&member.object, "JSON") {
            if method == "parse" && !self.safe_json_parses.contains(&range) {
                self.push(SemanticHazard::UncheckedJsonParse, range);
            } else if method == "stringify"
                && call.arguments.len() == 1
                && call.arguments.first().is_some_and(|argument| {
                    matches!(
                        argument,
                        CallArgument::Expression(argument)
                            if self.json_unserializable(argument)
                    )
                })
            {
                self.push(SemanticHazard::JsonStringifyUnserializable, range);
            }
        }
        if matches!(method.as_str(), "toString" | "toFixed")
            && let Some(CallArgument::Expression(argument)) = call.arguments.first()
            && let Expression::Literal(Literal::Number(number)) = argument.data()
            && let Ok(value) = self
                .source
                .token_text(number.data().token())
                .unwrap_or("")
                .parse::<i32>()
            && ((method == "toString" && !(2..=36).contains(&value))
                || (method == "toFixed" && !(0..=100).contains(&value)))
        {
            self.push(SemanticHazard::InvalidNumberFormatting, range);
        }
        if method == "sort"
            && call.arguments.is_empty()
            && matches!(member.object.data(), Expression::Array(_))
        {
            self.push(SemanticHazard::NumericDefaultSort, range);
        }
    }

    pub(super) fn json_unserializable(&self, expression: &Expr) -> bool {
        match expression.data() {
            Expression::Literal(Literal::BigInt(_))
            | Expression::Function(_)
            | Expression::Arrow(_) => true,
            Expression::Identifier(identifier) => {
                self.is_global_identifier(expression, "undefined")
                    || self
                        .variable_types
                        .get(self.identifier(identifier).as_ref())
                        .is_some_and(|ty| {
                            matches!(ty.as_str(), "bigint" | "BigInt" | "symbol" | "Symbol")
                        })
            }
            Expression::Call(_) => self.is_symbol_call(expression),
            _ => false,
        }
    }

    pub(super) fn is_object_keys_call(&self, call: &CallExpression) -> bool {
        let Expression::Member(member) = call.callee.data() else {
            return false;
        };
        self.is_global_identifier(&member.object, "Object")
            && self.member_name(member).as_deref() == Some("keys")
    }

    pub(super) fn is_json_parse_expr(&self, expression: &Expr) -> bool {
        let Expression::Call(call) = expression.data() else {
            return false;
        };
        let Expression::Member(member) = call.callee.data() else {
            return false;
        };
        self.is_global_identifier(&member.object, "JSON")
            && self.member_name(member).as_deref() == Some("parse")
    }

    pub(super) fn is_object_create_call(&self, expression: &Expr) -> bool {
        let Expression::Call(call) = expression.data() else {
            return false;
        };
        let Expression::Member(member) = call.callee.data() else {
            return false;
        };
        self.is_global_identifier(&member.object, "Object")
            && self.member_name(member).as_deref() == Some("create")
    }

    pub(super) fn is_symbol_call(&self, expression: &Expr) -> bool {
        let Expression::Call(call) = expression.data() else {
            return false;
        };
        self.is_global_identifier(&call.callee, "Symbol")
    }

    pub(super) fn is_to_string_tag(&self, name: &PropertyName) -> bool {
        let PropertyName::Computed(expression) = name else {
            return false;
        };
        let Expression::Member(member) = expression.data() else {
            return false;
        };
        self.is_global_identifier(&member.object, "Symbol")
            && self.member_name(member).as_deref() == Some("toStringTag")
    }
}

pub(crate) fn collect_program_facts(
    sources: &[Recovered<SourceFile>],
    edges: &[ResolvedModuleEdge],
    models: &mut BTreeMap<SourceId, SemanticModel>,
) {
    let source_map = sources
        .iter()
        .map(|source| (source.product().source_id(), source.product()))
        .collect::<BTreeMap<_, _>>();
    let mut additions = BTreeMap::<SourceId, Vec<HazardFact>>::new();

    for recovered in sources {
        let source = recovered.product();
        let source_id = source.source_id();
        let has_local_edge = edges.iter().any(|edge| edge.from == source_id);
        for statement in source.statements() {
            let edge = edges
                .iter()
                .find(|edge| edge.from == source_id && edge.specifier == statement.id());
            match statement.data() {
                Statement::Import(import) => {
                    if import.clause.is_none() {
                        if edge.is_none() {
                            push_program_fact(
                                &mut additions,
                                source_id,
                                SemanticHazard::UncheckedSideEffectImport,
                                statement.range(),
                                None,
                            );
                        }
                        continue;
                    }
                    let Some(edge) = edge else {
                        continue;
                    };
                    let Some(target) = source_map.get(&edge.to).copied() else {
                        continue;
                    };
                    let target_model = models
                        .get(&edge.to)
                        .expect("program model contains the edge target");
                    let commonjs = commonjs_exports(target, target_model);
                    let clause = import.clause.as_ref().expect("checked above");
                    if clause.default.is_some()
                        && commonjs.is_commonjs
                        && !has_esm_default_export(target)
                    {
                        push_program_fact(
                            &mut additions,
                            source_id,
                            SemanticHazard::InteropDependentDefaultImport,
                            statement.range(),
                            None,
                        );
                    }
                    if let Some(ImportBinding::Named(specifiers)) = &clause.binding {
                        let type_exports = exported_type_names(target);
                        for specifier in specifiers {
                            let Some(name) = module_export_name(source, &specifier.data().imported)
                            else {
                                continue;
                            };
                            if !import.type_only
                                && specifier.data().mode == ImportSpecifierMode::Value
                                && type_exports.contains(name.as_ref())
                            {
                                push_program_fact(
                                    &mut additions,
                                    source_id,
                                    SemanticHazard::TypeImportedAsValue,
                                    specifier.range(),
                                    None,
                                );
                            }
                            if commonjs.is_commonjs && !commonjs.named.contains(name.as_ref()) {
                                push_program_fact(
                                    &mut additions,
                                    source_id,
                                    SemanticHazard::CjsEsmNamedExportMismatch,
                                    specifier.range(),
                                    Some(
                                        format!(
                                            "CommonJS target does not statically export `{name}`"
                                        )
                                        .into_boxed_str(),
                                    ),
                                );
                            }
                        }
                    }
                }
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Specifiers {
                        type_only,
                        specifiers,
                        source: Some(_),
                        ..
                    },
                )) => {
                    let Some(edge) = edge else {
                        continue;
                    };
                    let Some(target) = source_map.get(&edge.to).copied() else {
                        continue;
                    };
                    let type_exports = exported_type_names(target);
                    for specifier in specifiers {
                        let Some(name) = module_export_name(source, &specifier.data().local) else {
                            continue;
                        };
                        if !*type_only
                            && specifier.data().mode == ExportSpecifierMode::Value
                            && type_exports.contains(name.as_ref())
                        {
                            push_program_fact(
                                &mut additions,
                                source_id,
                                SemanticHazard::TypeReexportedAsValue,
                                specifier.range(),
                                None,
                            );
                        }
                    }
                }
                Statement::Export(ExportDeclaration::Named(
                    ExportNamedDeclaration::Declaration(declaration),
                )) if has_local_edge && declaration_depends_on_inference(declaration) => {
                    push_program_fact(
                        &mut additions,
                        source_id,
                        SemanticHazard::DeclarationInferenceDependency,
                        declaration.range(),
                        None,
                    );
                }
                _ => {}
            }
        }
    }

    for (source_id, facts) in additions {
        let model = models
            .get_mut(&source_id)
            .expect("program facts only target checked modules");
        model.facts_mut().extend(facts);
    }
}

pub(super) fn push_program_fact(
    additions: &mut BTreeMap<SourceId, Vec<HazardFact>>,
    source_id: SourceId,
    hazard: SemanticHazard,
    range: TextRange,
    note: Option<Box<str>>,
) {
    additions.entry(source_id).or_default().push(HazardFact {
        hazard,
        range,
        note,
    });
}

pub(super) fn declaration_depends_on_inference(statement: &Stmt) -> bool {
    match statement.data() {
        Statement::Variable(variable) => variable
            .declarations
            .iter()
            .any(|declaration| declaration.data().type_annotation.is_none()),
        Statement::Function(function) => function.function.return_type.is_none(),
        _ => false,
    }
}

pub(super) fn exported_type_names<'a>(source: &'a SourceFile) -> HashSet<Cow<'a, str>> {
    source
        .statements()
        .iter()
        .filter_map(|statement| {
            let Statement::Export(ExportDeclaration::Named(ExportNamedDeclaration::Declaration(
                declaration,
            ))) = statement.data()
            else {
                return None;
            };
            match declaration.data() {
                Statement::Interface(interface) => {
                    source.identifier_text(interface.name.data().token())
                }
                Statement::TypeAlias(alias) => source.identifier_text(alias.name.data().token()),
                _ => None,
            }
        })
        .collect()
}

pub(super) struct CommonJsExports {
    pub(super) is_commonjs: bool,
    pub(super) named: HashSet<String>,
}

/// Returns whether `identifier` denotes the host-provided CommonJS global
/// (`module` or `exports`) rather than a user declaration that shadows it.
pub(super) fn is_commonjs_global(model: &SemanticModel, identifier: &IdentifierNode) -> bool {
    model
        .reference(identifier.id())
        .is_none_or(|symbol| model.symbol(symbol).kind() == SymbolKind::IntrinsicValue)
}

pub(super) fn commonjs_exports(source: &SourceFile, model: &SemanticModel) -> CommonJsExports {
    let mut exports = CommonJsExports {
        is_commonjs: false,
        named: HashSet::new(),
    };
    for statement in source.statements() {
        let Statement::Expression(statement) = statement.data() else {
            continue;
        };
        let Expression::Assignment(assignment) = statement.expression.data() else {
            continue;
        };
        let AssignmentTarget::Member(member) = assignment.left.data() else {
            continue;
        };
        let MemberProperty::Named(property) = &member.property else {
            continue;
        };
        let property_name = source
            .identifier_text(property.data().token())
            .unwrap_or_default();
        if let Expression::Member(namespace) = member.object.data() {
            let Expression::Identifier(module) = namespace.object.data() else {
                continue;
            };
            let MemberProperty::Named(namespace_property) = &namespace.property else {
                continue;
            };
            let module_name = source
                .identifier_text(module.data().token())
                .unwrap_or_default();
            let namespace_name = source
                .identifier_text(namespace_property.data().token())
                .unwrap_or_default();
            if module_name == "module"
                && namespace_name == "exports"
                && is_commonjs_global(model, module)
            {
                exports.is_commonjs = true;
                exports.named.insert(property_name.into_owned());
            }
            continue;
        }
        let Expression::Identifier(object) = member.object.data() else {
            continue;
        };
        let object_name = source
            .identifier_text(object.data().token())
            .unwrap_or_default();
        if !is_commonjs_global(model, object)
            || !matches!(object_name.as_ref(), "module" | "exports")
        {
            continue;
        }
        match (object_name.as_ref(), property_name.as_ref()) {
            ("module", "exports") => {
                exports.is_commonjs = true;
                let Expression::Object(object) = assignment.right.data() else {
                    continue;
                };
                for member in &object.members {
                    let name = match member.data() {
                        ObjectMember::Property(property) => &property.name,
                        ObjectMember::Method(method) => &method.name,
                        ObjectMember::Spread(_) | ObjectMember::Missing(_) => continue,
                    };
                    let name = match name {
                        PropertyName::Identifier(identifier) => {
                            source.identifier_text(identifier.data().token())
                        }
                        PropertyName::String(string) => source
                            .token_text(string.data().token())
                            .map(|name| Cow::Borrowed(name.trim_matches(['"', '\'']))),
                        _ => None,
                    };
                    if let Some(name) = name {
                        exports.named.insert(name.into_owned());
                    }
                }
            }
            ("exports", name) => {
                exports.is_commonjs = true;
                exports.named.insert(name.to_owned());
            }
            _ => {}
        }
    }
    exports
}

pub(super) fn has_esm_default_export(source: &SourceFile) -> bool {
    source.statements().iter().any(|statement| {
        matches!(
            statement.data(),
            Statement::Export(ExportDeclaration::Default(_))
        )
    })
}

pub(super) fn module_export_name<'a>(
    source: &'a SourceFile,
    name: &ModuleExportName,
) -> Option<Cow<'a, str>> {
    match name {
        ModuleExportName::Identifier(node) => source.identifier_text(node.data().token()),
        ModuleExportName::String(node) => {
            let text = source.source_text();
            let range = node.range();
            let start = text.utf16_to_byte(range.start()).ok()?;
            let end = text.utf16_to_byte(range.end()).ok()?;
            text.as_str()
                .get(start..end)
                .map(|value| Cow::Borrowed(value.trim_matches(['"', '\''])))
        }
        ModuleExportName::Missing(_) => None,
    }
}
