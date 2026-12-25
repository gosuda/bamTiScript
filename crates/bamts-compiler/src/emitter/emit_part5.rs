use super::*;

impl<'a> Emitter<'a> {
    /// The literal a `const` keeps in a declaration file (`declare const n =
    /// 42;`) instead of repeating it as a type; `None` for anything but a
    /// plain literal initializer.
    pub(super) fn render_literal_initializer(&self, initializer: &Expr) -> Option<String> {
        match initializer.data() {
            Expression::Parenthesized(inner) => self.render_literal_initializer(inner),
            Expression::Literal(
                Literal::String(_) | Literal::Number(_) | Literal::BigInt(_) | Literal::Boolean(_),
            ) => self.render_const_type(initializer),
            Expression::Template(template) if template.expressions.is_empty() => {
                self.render_const_type(initializer)
            }
            Expression::Unary(unary)
                if matches!(unary.operator, UnaryOperator::Minus | UnaryOperator::Plus)
                    && matches!(
                        unary.argument.data(),
                        Expression::Literal(Literal::Number(_) | Literal::BigInt(_))
                    ) =>
            {
                let sign = if unary.operator == UnaryOperator::Minus {
                    "-"
                } else {
                    ""
                };
                let operand = self.render_literal_initializer(&unary.argument)?;
                Some(format!("{sign}{operand}"))
            }
            _ => None,
        }
    }

    pub(super) fn render_const_type(&self, expression: &Expr) -> Option<String> {
        let type_id = self.model.node_type(expression.id())?;
        let rendered = self.render_inferred_type(type_id, VariableKind::Const);
        (!rendered.is_empty()).then_some(rendered)
    }

    pub(super) fn emit_function_signature_decl(&mut self, function: &FunctionLike) {
        let start = self.anchor.start();
        self.raw_decl_leading("function", start);
        if let Some(name) = &function.name {
            self.raw(" ");
            self.emit_ident(name);
        }
        self.emit_type_parameters(&function.type_parameters);
        self.emit_params_decl(&function.parameters);
        if let Some(return_type) = &function.return_type {
            self.raw(": ");
            self.emit_type(&return_type.data().type_node);
        } else if let Some(name) = &function.name {
            // No explicit return annotation: look up the function's symbol
            // and infer the return type from its signature as tsc does.
            let name_text = self.text(name.data().token()).unwrap_or("");
            if let Some(symbol) = self.model.lookup_value(self.current_scope, name_text) {
                let type_id = self.model.symbol_type(symbol);
                if let Type::Function(signature) = self.model.types().get(type_id) {
                    let ret = signature.return_type();
                    let rendered =
                        render_type_declaration(self.model, ret, self.current_indent_spaces());
                    if !rendered.is_empty() {
                        self.raw(": ");
                        self.raw(&rendered);
                    }
                }
            }
        }
        self.raw(";");
    }

    pub(super) fn emit_params_decl(&mut self, parameters: &[ParameterNode]) {
        self.raw("(");
        let mut last_end: Option<Utf16Pos> = None;
        for (index, parameter) in parameters.iter().enumerate() {
            if index > 0 {
                if let Some(end) = last_end {
                    self.emit_trailing_element_comments(end);
                }
                self.raw(", ");
            }
            self.emit_leading_element_comments(parameter.range().start());
            let parameter = parameter.data();
            if let Some(accessibility) = parameter.modifiers.accessibility {
                self.raw(accessibility_str(accessibility));
                self.raw(" ");
            }
            if parameter.modifiers.is_readonly {
                self.raw("readonly ");
            }
            self.emit_pattern(&parameter.binding);
            if parameter.optional {
                self.raw("?");
            }
            if let Some(annotation) = &parameter.type_annotation {
                self.raw(": ");
                self.emit_type(&annotation.data().type_node);
                last_end = Some(annotation.range().end());
            } else {
                if matches!(parameter.binding.data(), BindingPattern::Rest(_)) {
                    self.raw(": any[]");
                }
                last_end = Some(parameter.binding.range().end());
            }
        }
        self.raw(")");
    }

    pub(super) fn emit_class_core_decl(&mut self, class: &ClassDeclaration) {
        let range = self.anchor;
        let start = self.anchor.start();
        if class.modifiers.is_abstract {
            self.raw_decl_leading("abstract ", start);
        }
        self.raw_decl_leading("class", start);
        if let Some(name) = &class.name {
            self.raw(" ");
            self.emit_ident(name);
        }
        self.emit_type_parameters(&class.type_parameters);
        if let Some(heritage) = &class.extends {
            self.raw(" extends ");
            self.emit_expression_prec(&heritage.expression, P_CALL_MEMBER);
            self.emit_type_arguments(&heritage.type_arguments);
        }
        if !class.implements.is_empty() {
            self.raw(" implements ");
            for (index, interface) in class.implements.iter().enumerate() {
                if index > 0 {
                    self.raw(", ");
                }
                self.emit_type(interface);
            }
        }
        if let Some(brace) = self.source_pos_of(range, '{') {
            let space = Utf16Pos::new(brace.get().saturating_sub(1));
            self.raw_mapped_token(" ", space, 1);
        } else {
            self.raw(" ");
        }
        self.emit_class_body_decl(&class.members, range);
    }

    pub(super) fn emit_class_body_decl(&mut self, members: &[ClassMemberNode], range: TextRange) {
        self.raw("{");
        self.last_mapped_end = None;
        let has_private_name = members
            .iter()
            .any(|member| Self::member_has_private_name(member.data()));
        let has = has_private_name
            || members
                .iter()
                .any(|member| self.class_member_emits_decl(member.data()));
        if has {
            self.newline();
            self.indent += 1;
        }
        let mut printed_private_name = false;
        let mut bare_private_methods: Vec<String> = Vec::new();
        for member in members {
            if Self::member_has_private_name(member.data()) {
                if !printed_private_name {
                    self.raw("#private;");
                    self.newline();
                    printed_private_name = true;
                }
                continue;
            }
            if let Some(key) = self.bare_private_method_name(member.data()) {
                if bare_private_methods.contains(&key) {
                    continue;
                }
                bare_private_methods.push(key);
            }
            if self.class_member_emits_decl(member.data()) {
                self.emit_jsdoc_for_range(member.range());
            }
            if self.emit_class_member_decl(member) {
                self.newline();
            }
        }
        if has {
            self.indent -= 1;
        } else {
            self.newline();
        }
        self.raw_mapped_eol("}", range, '}');
    }

    pub(super) fn class_member_emits_decl(&self, member: &ClassMember) -> bool {
        !matches!(
            member,
            ClassMember::StaticBlock(_) | ClassMember::Missing(_) | ClassMember::Semicolon
        )
    }

    pub(super) fn member_has_private_name(member: &ClassMember) -> bool {
        match member {
            ClassMember::Method(method) => matches!(method.name, PropertyName::Private(_)),
            ClassMember::Property(property) => {
                matches!(property.name, PropertyName::Private(_))
            }
            ClassMember::AutoAccessor(accessor) => {
                matches!(accessor.name, PropertyName::Private(_))
            }
            _ => false,
        }
    }

    pub(super) fn bare_private_method_name(&self, member: &ClassMember) -> Option<String> {
        if let ClassMember::Method(method) = member
            && method.modifiers.accessibility == Some(Accessibility::Private)
            && method.modifier == PropertyModifier::None
            && let PropertyName::Identifier(name) = &method.name
            && let Some(key) = self.text(name.data().token())
        {
            return Some(key.to_owned());
        }
        None
    }

    pub(super) fn emit_class_member_decl(&mut self, member: &ClassMemberNode) -> bool {
        match member.data() {
            ClassMember::Constructor(constructor) => {
                self.anchor = member.range();
                if let Some(accessibility) = constructor.modifiers.accessibility
                    && accessibility != Accessibility::Public
                {
                    let start = self.anchor.start();
                    self.raw_decl_leading(accessibility_str(accessibility), start);
                    self.raw(" ");
                }
                let start = self.anchor.start();
                self.raw_decl_leading("constructor", start);
                self.emit_params_decl(&constructor.parameters);
                self.raw(";");
                true
            }
            ClassMember::Method(method) => {
                self.anchor = member.range();
                if method.modifiers.accessibility == Some(Accessibility::Private) {
                    self.emit_member_modifiers_decl(&method.modifiers);
                    match method.modifier {
                        PropertyModifier::Get => {
                            let start = self.anchor.start();
                            self.raw_decl_leading("get ", start);
                        }
                        PropertyModifier::Set => {
                            let start = self.anchor.start();
                            self.raw_decl_leading("set ", start);
                        }
                        PropertyModifier::None => {}
                    }
                    self.emit_property_name(&method.name);
                    match method.modifier {
                        PropertyModifier::Get => self.raw("();"),
                        PropertyModifier::Set => self.raw("(value);"),
                        PropertyModifier::None => {
                            if method.optional {
                                self.raw("?");
                            }
                            self.raw(";");
                        }
                    }
                    return true;
                }
                self.emit_member_modifiers_decl(&method.modifiers);
                match method.modifier {
                    PropertyModifier::Get => {
                        let start = self.anchor.start();
                        self.raw_decl_leading("get ", start);
                    }
                    PropertyModifier::Set => {
                        let start = self.anchor.start();
                        self.raw_decl_leading("set ", start);
                    }
                    PropertyModifier::None => {}
                }
                self.emit_property_name(&method.name);
                if method.optional {
                    self.raw("?");
                }
                self.emit_type_parameters(&method.function.type_parameters);
                self.emit_params_decl(&method.function.parameters);
                if let Some(return_type) = &method.function.return_type {
                    self.raw(": ");
                    self.emit_type(&return_type.data().type_node);
                } else if let Some(inferred) = self.model.member_inferred_return(member.id()) {
                    let rendered =
                        render_type_declaration(self.model, inferred, self.current_indent_spaces());
                    if !rendered.is_empty() {
                        self.raw(": ");
                        self.raw(&rendered);
                    }
                }
                self.raw(";");
                true
            }
            ClassMember::Property(property) => {
                self.anchor = member.range();
                if property.modifiers.accessibility == Some(Accessibility::Private) {
                    self.emit_member_modifiers_decl(&property.modifiers);
                    self.emit_property_name(&property.name);
                    if property.optional {
                        self.raw("?");
                    }
                    self.raw(";");
                    return true;
                }
                self.emit_member_modifiers_decl(&property.modifiers);
                self.emit_property_name(&property.name);
                if property.optional {
                    self.raw("?");
                }
                if let Some(annotation) = &property.type_annotation {
                    self.raw(": ");
                    self.emit_type(&annotation.data().type_node);
                } else if let Some(initializer) = &property.initializer
                    && let Some(type_id) = self.model.node_type(initializer.id())
                {
                    let rendered =
                        render_type_declaration(self.model, type_id, self.current_indent_spaces());
                    if !rendered.is_empty() {
                        self.raw(": ");
                        self.raw(&rendered);
                    }
                }
                self.raw(";");
                true
            }
            ClassMember::AutoAccessor(accessor) => {
                self.anchor = member.range();
                if accessor.modifiers.accessibility == Some(Accessibility::Private) {
                    self.emit_member_modifiers_decl(&accessor.modifiers);
                    let start = self.anchor.start();
                    self.raw_decl_leading("accessor ", start);
                    self.emit_property_name(&accessor.name);
                    self.raw(";");
                    return true;
                }
                self.emit_member_modifiers_decl(&accessor.modifiers);
                let start = self.anchor.start();
                self.raw_decl_leading("accessor ", start);
                self.emit_property_name(&accessor.name);
                if let Some(annotation) = &accessor.type_annotation {
                    self.raw(": ");
                    self.emit_type(&annotation.data().type_node);
                }
                self.raw(";");
                true
            }
            ClassMember::IndexSignature(signature) => {
                self.anchor = member.range();
                if signature.readonly {
                    let start = self.anchor.start();
                    self.raw_decl_leading("readonly ", start);
                }
                self.raw("[");
                self.emit_params_decl_inner(&signature.parameters);
                self.raw("]: ");
                self.emit_type(&signature.type_annotation.data().type_node);
                self.raw(";");
                true
            }
            ClassMember::StaticBlock(_) | ClassMember::Semicolon => false,
            ClassMember::Missing(_) => {
                self.diag_here(codes::MISSING_MEMBER, "cannot emit a missing class member");
                false
            }
        }
    }

    pub(super) fn emit_params_decl_inner(&mut self, parameters: &[ParameterNode]) {
        let mut last_end: Option<Utf16Pos> = None;
        for (index, parameter) in parameters.iter().enumerate() {
            if index > 0 {
                if let Some(end) = last_end {
                    self.emit_trailing_element_comments(end);
                }
                self.raw(", ");
            }
            self.emit_leading_element_comments(parameter.range().start());
            let parameter = parameter.data();
            self.emit_pattern(&parameter.binding);
            if let Some(annotation) = &parameter.type_annotation {
                self.raw(": ");
                self.emit_type(&annotation.data().type_node);
                last_end = Some(annotation.range().end());
            } else {
                last_end = Some(parameter.binding.range().end());
            }
        }
    }

    pub(super) fn emit_member_modifiers_decl(&mut self, modifiers: &DeclarationModifiers) {
        if let Some(accessibility) = modifiers.accessibility
            && accessibility != Accessibility::Public
        {
            let start = self.anchor.start();
            self.raw_decl_leading(accessibility_str(accessibility), start);
            self.raw(" ");
        }
        if modifiers.is_static {
            let start = self.anchor.start();
            self.raw_decl_leading("static ", start);
        }
        if modifiers.is_abstract {
            let start = self.anchor.start();
            self.raw_decl_leading("abstract ", start);
        }
        if modifiers.is_readonly {
            let start = self.anchor.start();
            self.raw_decl_leading("readonly ", start);
        }
    }

    pub(super) fn emit_interface_decl(&mut self, interface: &InterfaceDeclaration) {
        let iface = self.anchor;
        let start = self.anchor.start();
        self.raw_decl_leading("interface ", start);
        self.emit_ident(&interface.name);
        self.emit_type_parameters(&interface.type_parameters);
        if !interface.extends.is_empty() {
            self.raw(" extends ");
            for (index, reference) in interface.extends.iter().enumerate() {
                if index > 0 {
                    self.raw(", ");
                }
                self.emit_type_reference(reference);
            }
        }
        if let Some(brace) = self.source_pos_of(self.anchor, '{') {
            let space = Utf16Pos::new(brace.get().saturating_sub(1));
            self.raw_mapped_token(" ", space, 1);
        } else {
            self.raw(" ");
        }
        self.last_mapped_end = None;
        if interface.members.is_empty() {
            // Authority: importTag16 a.d.ts expands tight-authored
            // `export interface I {}` to `{\n}` (0 tight / 21 expand in
            // true declaration outputs). Object types keep the shared
            // tight branch below, so the split lives here, not there.
            self.raw("{");
            self.newline();
            self.raw("}");
        } else {
            self.emit_type_members_block(&interface.members);
        }
        if let Some(close) = self.source_pos_of_last(iface, '}') {
            let end = Utf16Pos::new(close.get().saturating_add(1));
            if let Ok(range) = TextRange::new(close, end) {
                self.last_mapped_end = Some(range);
            }
        }
    }

    pub(super) fn emit_type_alias_decl(&mut self, alias: &TypeAliasDeclaration) {
        let start = self.anchor.start();
        self.raw_decl_leading("type ", start);
        self.emit_ident(&alias.name);
        self.emit_type_parameters(&alias.type_parameters);
        self.raw(" = ");
        self.emit_type(&alias.type_node);
        self.raw(";");
    }

    pub(super) fn emit_enum_decl(&mut self, declaration: &EnumDeclaration) {
        self.emit_declare_prefix();
        if declaration.is_const {
            let start = self.anchor.start();
            self.raw_decl_leading("const ", start);
        }
        let start = self.anchor.start();
        self.raw_decl_leading("enum ", start);
        self.emit_ident(&declaration.name);
        self.raw(" ");
        if declaration.members.is_empty() {
            self.raw("{}");
            return;
        }
        self.raw("{");
        self.newline();
        self.indent += 1;
        let count = declaration.members.len();
        for (index, member) in declaration.members.iter().enumerate() {
            let member = member.data();
            self.emit_property_name(&member.name);
            if let Some(initializer) = &member.initializer {
                self.raw(" = ");
                self.emit_expression_prec(initializer, P_ASSIGN);
            }
            if index + 1 < count {
                self.raw(",");
            }
            self.newline();
        }
        self.indent -= 1;
        self.raw("}");
    }

    pub(super) fn emit_namespace_decl(
        &mut self,
        id: crate::syntax::NodeId,
        namespace: &NamespaceDeclaration,
    ) {
        self.emit_declare_prefix();
        match &namespace.name {
            NamespaceName::Identifier { name, keyword } => {
                let start = self.anchor.start();
                self.raw_decl_leading(keyword.as_str(), start);
                self.raw(" ");
                self.emit_ident(name);
            }
            NamespaceName::StringLiteral(name) => {
                let start = self.anchor.start();
                self.raw_decl_leading("module ", start);
                self.emit_string(name);
            }
            NamespaceName::Global { .. } => {
                let start = self.anchor.start();
                self.raw_decl_leading("global", start);
            }
        }
        if let Some(brace) = self.source_pos_of(self.anchor, '{') {
            let space = Utf16Pos::new(brace.get().saturating_sub(1));
            self.raw_mapped_token(" ", space, 1);
            self.raw_mapped_token("{", brace, 1);
            self.last_mapped_end = None;
        } else {
            self.raw(" {");
        }
        let body = namespace.body.data();
        if body.statements.is_empty() {
            if !matches!(namespace.name, NamespaceName::StringLiteral(_)) {
                self.newline();
            }
            self.raw_mapped_eol("}", self.anchor, '}');
            return;
        }
        self.newline();
        self.indent += 1;
        let saved_ambient = self.decl_ambient;
        self.decl_ambient = false;
        let saved_scope = self.current_scope;
        // Function declarations inside the body resolve unqualified names
        // (inferred return types) against the namespace's local scope, which
        // holds the member bindings, not the enclosing module scope.
        if let Some(scope) = self.model.namespace_local_scope(id) {
            self.current_scope = scope;
        }
        let saved_drop = self.decl_drop_member_export;
        // String-named `module "..."` bodies are external module declarations
        // and keep member `export`; identifier-named namespaces and `global`
        // expose members through the container, so tsc drops the keyword.
        self.decl_drop_member_export = !matches!(&namespace.name, NamespaceName::StringLiteral(_));
        for statement in &body.statements {
            if self.emit_declaration(statement) {
                self.newline();
            }
        }
        self.decl_drop_member_export = saved_drop;
        self.current_scope = saved_scope;
        self.decl_ambient = saved_ambient;
        self.indent -= 1;
        self.raw_mapped_eol("}", self.anchor, '}');
    }

    // ---- types ------------------------------------------------------------

    pub(super) fn emit_type_parameters(&mut self, parameters: &Option<TypeParameterList>) {
        let Some(list) = parameters else {
            return;
        };
        if list.parameters.is_empty() {
            return;
        }
        self.raw("<");
        for (index, parameter) in list.parameters.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            self.emit_type_parameter(parameter.data());
        }
        self.raw(">");
    }

    pub(super) fn emit_type_parameter(&mut self, parameter: &TypeParameter) {
        match parameter.variance {
            Variance::In => self.raw("in "),
            Variance::Out => self.raw("out "),
            Variance::InOut => self.raw("in out "),
            Variance::Invariant => {}
        }
        self.emit_ident(&parameter.name);
        if let Some(constraint) = &parameter.constraint {
            self.raw(" extends ");
            self.emit_type(constraint);
        }
        if let Some(default) = &parameter.default {
            self.raw(" = ");
            self.emit_type(default);
        }
    }

    pub(super) fn emit_type_arguments(&mut self, arguments: &Option<TypeArgumentList>) {
        let Some(list) = arguments else {
            return;
        };
        if list.arguments.is_empty() {
            return;
        }
        self.raw("<");
        for (index, argument) in list.arguments.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            // tsc wraps generic function-type and constructor-type arguments
            // (those with their own type parameters) in parentheses to
            // disambiguate `<<T>() => T>` from a misplaced `<<`. Non-generic
            // function types like `() => number` stay unwrapped.
            // See baselines: declarationEmitFirstTypeArgumentGenericFunctionType.d.ts
            // and declFileForFunctionTypeAsTypeParameter.d.ts.
            let needs_parens = match self.unwrap_type(argument).data() {
                TypeNode::Function(ft) => ft
                    .type_parameters
                    .as_ref()
                    .is_some_and(|tp| !tp.parameters.is_empty()),
                TypeNode::Constructor(ct) => ct
                    .function
                    .type_parameters
                    .as_ref()
                    .is_some_and(|tp| !tp.parameters.is_empty()),
                _ => false,
            };
            if needs_parens {
                self.raw("(");
            }
            self.emit_type(argument);
            if needs_parens {
                self.raw(")");
            }
        }
        self.raw(">");
    }

    pub(super) fn emit_type_reference(&mut self, reference: &TypeReference) {
        self.emit_entity_name(&reference.name);
        self.emit_type_arguments(&reference.type_arguments);
    }

    pub(super) fn emit_type(&mut self, ty: &Ty) {
        let previous = self.anchor;
        self.anchor = ty.range();
        match ty.data() {
            TypeNode::Keyword(keyword) => self.raw(keyword_type_str(*keyword)),
            TypeNode::Literal(literal) => self.emit_type_literal(literal),
            TypeNode::Reference(reference) => self.emit_type_reference(reference),
            TypeNode::Union(members) => self.emit_union(members),
            TypeNode::Intersection(members) => self.emit_intersection(members),
            TypeNode::Array(element) => {
                self.emit_type_postfix_operand(element);
                self.raw("[]");
            }
            TypeNode::Tuple(tuple) => self.emit_tuple(tuple),
            TypeNode::Object(object) => self.emit_object_type(object),
            TypeNode::Function(function) => self.emit_function_type(function),
            TypeNode::Constructor(constructor) => {
                if constructor.is_abstract {
                    self.raw("abstract ");
                }
                self.raw("new ");
                self.emit_function_type_body_arrow(&constructor.function);
            }
            TypeNode::Query(query) => {
                self.raw("typeof ");
                self.emit_entity_name(&query.name);
                self.emit_type_arguments(&query.type_arguments);
            }
            TypeNode::Operator { operator, operand } => {
                self.raw(type_operator_str(*operator));
                self.raw(" ");
                self.emit_type_operator_operand(operand);
            }
            TypeNode::IndexedAccess(indexed) => {
                self.emit_type_postfix_operand(&indexed.object_type);
                self.raw("[");
                self.emit_type(&indexed.index_type);
                self.raw("]");
            }
            TypeNode::Conditional(conditional) => {
                self.emit_type(&conditional.check_type);
                self.raw(" extends ");
                self.emit_type(&conditional.extends_type);
                self.raw(" ? ");
                self.emit_type(&conditional.true_type);
                self.raw(" : ");
                self.emit_type(&conditional.false_type);
            }
            TypeNode::Mapped(mapped) => self.emit_mapped_type(mapped),
            TypeNode::Infer(infer) => {
                self.raw("infer ");
                self.emit_ident(&infer.parameter.data().name);
                if let Some(constraint) = &infer.parameter.data().constraint {
                    self.raw(" extends ");
                    self.emit_type(constraint);
                }
            }
            TypeNode::Import(import) => {
                self.raw("import(");
                self.emit_string(&import.argument);
                self.raw(")");
                if let Some(qualifier) = &import.qualifier {
                    self.raw(".");
                    self.emit_entity_name(qualifier);
                }
                self.emit_type_arguments(&import.type_arguments);
            }
            TypeNode::TemplateLiteral(template) => self.emit_template_literal_type(template),
            TypeNode::Parenthesized(inner) => self.emit_type(inner),
            TypeNode::This => self.raw("this"),
            TypeNode::Predicate(predicate) => self.emit_type_predicate(predicate),
            TypeNode::Missing(_) => {
                self.diag_here(codes::MISSING_TYPE, "cannot emit a missing type node");
                self.raw("any");
            }
        }
        self.anchor = previous;
    }

    pub(super) fn emit_type_literal(&mut self, literal: &TypeLiteral) {
        match literal {
            TypeLiteral::String(node) => self.emit_token(node.data().token()),
            TypeLiteral::Number(node) => self.emit_token(node.data().token()),
            TypeLiteral::BigInt(node) => self.emit_token(node.data().token()),
            TypeLiteral::Boolean(node) => self.emit_token(node.data().token()),
            TypeLiteral::Null(node) => match self.text(node.data().token()) {
                Some(text) if !text.is_empty() => self.raw(text),
                _ => self.raw("null"),
            },
            TypeLiteral::Unary { operator, operand } => {
                self.raw(unary_operator_str(*operator));
                self.emit_type(operand);
            }
        }
    }

    pub(super) fn emit_union(&mut self, members: &[Ty]) {
        for (index, member) in members.iter().enumerate() {
            if index > 0 {
                self.raw(" | ");
            }
            if is_low_precedence_type(self.unwrap_type(member)) {
                self.raw("(");
                self.emit_type(member);
                self.raw(")");
            } else {
                self.emit_type(member);
            }
        }
    }

    pub(super) fn emit_intersection(&mut self, members: &[Ty]) {
        for (index, member) in members.iter().enumerate() {
            if index > 0 {
                self.raw(" & ");
            }
            let inner = self.unwrap_type(member);
            if is_low_precedence_type(inner) || matches!(inner.data(), TypeNode::Union(_)) {
                self.raw("(");
                self.emit_type(member);
                self.raw(")");
            } else {
                self.emit_type(member);
            }
        }
    }

    pub(super) fn emit_type_postfix_operand(&mut self, ty: &Ty) {
        let inner = self.unwrap_type(ty);
        let wrap = is_low_precedence_type(inner)
            || matches!(
                inner.data(),
                TypeNode::Union(_) | TypeNode::Intersection(_) | TypeNode::Operator { .. }
            );
        if wrap {
            self.raw("(");
            self.emit_type(ty);
            self.raw(")");
        } else {
            self.emit_type(ty);
        }
    }

    pub(super) fn emit_type_operator_operand(&mut self, ty: &Ty) {
        let inner = self.unwrap_type(ty);
        if is_low_precedence_type(inner)
            || matches!(inner.data(), TypeNode::Union(_) | TypeNode::Intersection(_))
        {
            self.raw("(");
            self.emit_type(ty);
            self.raw(")");
        } else {
            self.emit_type(ty);
        }
    }

    pub(super) fn emit_tuple(&mut self, tuple: &TupleType) {
        if tuple.readonly {
            self.raw("readonly ");
        }
        self.raw("[");
        for (index, element) in tuple.elements.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            if element.rest {
                self.raw("...");
            }
            if let Some(name) = &element.name {
                self.emit_ident(name);
                if element.optional {
                    self.raw("?");
                }
                self.raw(": ");
                self.emit_type(&element.type_node);
            } else {
                self.emit_type(&element.type_node);
                if element.optional {
                    self.raw("?");
                }
            }
        }
        self.raw("]");
    }

    pub(super) fn emit_object_type(&mut self, object: &ObjectType) {
        self.emit_type_members_block(&object.members);
    }

    pub(super) fn emit_type_members_block(&mut self, members: &[TypeMemberNode]) {
        if members.is_empty() {
            self.raw("{}");
            return;
        }
        self.raw("{");
        self.last_mapped_end = None;
        self.newline();
        self.indent += 1;
        for member in members {
            self.anchor = member.range();
            self.emit_type_member(member.data());
            self.newline();
        }
        self.indent -= 1;
        self.raw("}");
    }

    pub(super) fn emit_type_member(&mut self, member: &TypeMember) {
        match member {
            TypeMember::Property(property) => {
                if property.readonly {
                    self.raw("readonly ");
                }
                self.emit_property_name(&property.name);
                if property.optional {
                    self.raw("?");
                }
                if let Some(annotation) = &property.type_annotation {
                    self.raw(": ");
                    self.emit_type(&annotation.data().type_node);
                }
                self.raw(";");
            }
            TypeMember::Method(method) => {
                self.emit_property_name(&method.name);
                if method.optional {
                    self.raw("?");
                }
                self.emit_function_type_body(&method.function);
                self.raw(";");
            }
            TypeMember::Call(call) => {
                self.emit_function_type_body(&call.function);
                self.raw(";");
            }
            TypeMember::Construct(construct) => {
                self.raw("new ");
                self.emit_function_type_body(&construct.function.function);
                self.raw(";");
            }
            TypeMember::Index(index) => {
                if index.readonly {
                    self.raw("readonly ");
                }
                self.raw("[");
                self.emit_function_type_parameters(&index.parameters);
                self.raw("]: ");
                self.emit_type(&index.type_annotation.data().type_node);
                self.raw(";");
            }
            TypeMember::Missing(_) => {
                self.diag_here(codes::MISSING_MEMBER, "cannot emit a missing type member");
            }
        }
    }

    pub(super) fn emit_function_type(&mut self, function: &FunctionType) {
        self.emit_function_type_body_arrow(function);
    }

    pub(super) fn emit_function_type_body_arrow(&mut self, function: &FunctionType) {
        self.emit_type_parameters(&function.type_parameters);
        let start = self.anchor.start();
        self.raw_decl_leading("(", start);
        self.emit_function_type_parameters(&function.parameters);
        self.raw(") => ");
        self.emit_type(&function.return_type);
    }

    pub(super) fn emit_function_type_body(&mut self, function: &FunctionType) {
        self.emit_type_parameters(&function.type_parameters);
        let start = self.anchor.start();
        self.raw_decl_leading("(", start);
        self.emit_function_type_parameters(&function.parameters);
        self.raw("): ");
        self.emit_type(&function.return_type);
    }

    pub(super) fn emit_function_type_parameters(&mut self, parameters: &[FunctionTypeParameter]) {
        for (index, parameter) in parameters.iter().enumerate() {
            if index > 0 {
                self.raw(", ");
            }
            if parameter.rest {
                self.raw("...");
            }
            self.emit_ident(&parameter.name);
            if parameter.optional {
                self.raw("?");
            }
            self.raw(": ");
            self.emit_type(&parameter.type_annotation.data().type_node);
        }
    }

    pub(super) fn emit_mapped_type(&mut self, mapped: &MappedType) {
        self.raw("{");
        self.newline();
        self.indent += 1;
        match mapped.readonly_modifier {
            MappedModifier::Preserve => {}
            MappedModifier::Add => self.raw("readonly "),
            MappedModifier::Remove => self.raw("-readonly "),
        }
        self.raw("[");
        self.emit_ident(&mapped.parameter.data().name);
        self.raw(" in ");
        if let Some(constraint) = &mapped.parameter.data().constraint {
            self.emit_type(constraint);
        }
        if let Some(name_type) = &mapped.name_type {
            self.raw(" as ");
            self.emit_type(name_type);
        }
        self.raw("]");
        match mapped.optional_modifier {
            MappedModifier::Preserve => {}
            MappedModifier::Add => self.raw("?"),
            MappedModifier::Remove => self.raw("-?"),
        }
        if let Some(value_type) = &mapped.value_type {
            self.raw(": ");
            self.emit_type(value_type);
        }
        self.raw(";");
        self.indent -= 1;
        self.newline();
        self.raw("}");
    }

    pub(super) fn emit_template_literal_type(&mut self, template: &TemplateLiteralType) {
        if template.elements.is_empty() {
            return;
        }
        self.emit_token(template.elements[0].data().token());
        for (index, ty) in template.types.iter().enumerate() {
            self.emit_type(ty);
            if let Some(element) = template.elements.get(index + 1) {
                self.emit_token(element.data().token());
            }
        }
    }

    pub(super) fn emit_type_predicate(&mut self, predicate: &TypePredicate) {
        if predicate.asserts {
            self.raw("asserts ");
        }
        self.emit_entity_name(&predicate.parameter_name);
        if let Some(ty) = &predicate.type_node {
            self.raw(" is ");
            self.emit_type(ty);
        }
    }

    pub(super) fn unwrap_type<'t>(&self, ty: &'t Ty) -> &'t Ty {
        match ty.data() {
            TypeNode::Parenthesized(inner) => self.unwrap_type(inner),
            _ => ty,
        }
    }
}
