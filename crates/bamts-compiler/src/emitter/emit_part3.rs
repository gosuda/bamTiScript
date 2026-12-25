use super::*;

impl<'a> Emitter<'a> {
    // =======================================================================
    // expressions (precedence-aware)
    // =======================================================================

    pub(super) fn emit_expression(&mut self, expression: &Expr) {
        self.emit_expression_prec(expression, 0);
    }

    pub(super) fn emit_expression_prec(&mut self, expression: &Expr, min_prec: u8) {
        let previous = self.anchor;
        self.anchor = expression.range();
        let prec = self.expression_prec(expression);
        let parenthesize = prec < min_prec;
        if parenthesize {
            self.raw("(");
        }
        if self
            .class_iifes
            .is_some_and(|marked| marked.contains(&expression.id()))
        {
            self.raw("/** @class */ ");
        }
        self.emit_expression_inner(expression);
        if parenthesize {
            self.raw(")");
        }
        self.anchor = previous;
    }

    pub(super) fn expression_prec(&self, expression: &Expr) -> u8 {
        if let Some(value) = self.enum_facts.const_use(expression.id()) {
            return match value.number() {
                Some(number) if number.to_f64().is_sign_negative() => P_UNARY,
                _ => P_PRIMARY,
            };
        }
        match expression.data() {
            Expression::Sequence(_) => P_SEQUENCE,
            Expression::Assignment(_) | Expression::Arrow(_) | Expression::Yield(_) => P_ASSIGN,
            Expression::Conditional(_) => P_CONDITIONAL,
            Expression::Logical(logical) => match logical.operator {
                LogicalOperator::And => P_LOGICAL_AND,
                LogicalOperator::Or => P_LOGICAL_OR,
                LogicalOperator::Nullish => P_NULLISH,
            },
            Expression::Binary(binary) => binary_prec(binary.operator),
            Expression::Unary(_) | Expression::Await(_) => P_UNARY,
            Expression::Update(update) => {
                if update.prefix {
                    P_UNARY
                } else {
                    P_POSTFIX
                }
            }
            Expression::Call(_)
            | Expression::New(_)
            | Expression::Member(_)
            | Expression::TaggedTemplate(_)
            | Expression::Import(_) => P_CALL_MEMBER,
            // A parenthesized node always prints its own parens (matching
            // tsc, which round-trips both source parens and the parens its
            // transforms synthesize), so it is opaque to outer precedence.
            Expression::Parenthesized(_) => P_PRIMARY,
            Expression::As(as_expr) => self.expression_prec(&as_expr.expression),
            Expression::Satisfies(satisfies) => self.expression_prec(&satisfies.expression),
            Expression::TypeAssertion(assertion) => self.expression_prec(&assertion.expression),
            Expression::NonNull(non_null) => self.expression_prec(&non_null.expression),
            _ => P_PRIMARY,
        }
    }

    pub(super) fn emit_expression_inner(&mut self, expression: &Expr) {
        if let Some(replacement) = self
            .jsx_plan
            .and_then(|plan| plan.expression_desugars.get(&expression.id()))
            .cloned()
        {
            self.emit_expression_inner(&replacement);
            return;
        }
        if let Some(value) = self.enum_facts.const_use(expression.id()) {
            self.emit_enum_scalar(value);
            return;
        }
        match expression.data() {
            Expression::Identifier(ident) => self.emit_ident_expression(ident),
            Expression::This => self.raw("this"),
            Expression::Super => self.raw("super"),
            Expression::Literal(literal) => self.emit_literal(literal),
            Expression::Template(template) => self.emit_template(template),
            Expression::TaggedTemplate(tagged) => {
                self.emit_expression_prec(&tagged.tag, P_CALL_MEMBER);
                if matches!(
                    self.unwrap_expression(&tagged.tag).data(),
                    Expression::Call(_) | Expression::New(_)
                ) {
                    self.raw(" ");
                }
                self.emit_template(&tagged.template);
            }
            Expression::Array(array) => self.emit_array(array, expression.id()),
            Expression::Object(object) => {
                self.emit_object(object, expression.id(), expression.range())
            }
            Expression::Function(function) => {
                self.emit_function_expression_js(&function.function, self.anchor)
            }
            Expression::Class(class) => self.emit_class_js(&class.class),
            Expression::Arrow(arrow) => self.emit_arrow_js(arrow, self.anchor),
            Expression::Call(_) | Expression::Member(_) => self.emit_access_chain(expression),
            Expression::New(new) => self.emit_new(new),
            Expression::Await(await_expr) => {
                self.raw("await ");
                self.emit_expression_prec(&await_expr.argument, P_UNARY);
            }
            Expression::Yield(yield_expr) => self.emit_yield(yield_expr),
            Expression::Unary(unary) => self.emit_unary(unary),
            Expression::Update(update) => self.emit_update(update),
            Expression::Binary(binary) => self.emit_binary(binary),
            Expression::Logical(logical) => self.emit_logical(logical),
            Expression::Conditional(conditional) => self.emit_conditional(conditional),
            Expression::Assignment(assignment) => self.emit_assignment(assignment),
            Expression::Sequence(_) => self.emit_sequence(expression),
            Expression::Parenthesized(inner) => {
                self.raw("(");
                self.emit_glued_leading_comments(inner.range().start());
                self.emit_expression_prec(inner, 0);
                self.emit_trailing_element_comments(inner.range().end());
                self.raw(")");
            }
            Expression::As(as_expr) => self.emit_expression_prec(&as_expr.expression, 0),
            Expression::Satisfies(satisfies) => {
                self.emit_expression_prec(&satisfies.expression, 0);
            }
            Expression::TypeAssertion(assertion) => {
                self.emit_expression_prec(&assertion.expression, 0);
            }
            Expression::NonNull(non_null) => self.emit_expression_prec(&non_null.expression, 0),
            Expression::Import(import) => {
                self.raw("import(");
                self.emit_expression_prec(&import.source, P_ASSIGN);
                if let Some(options) = &import.options {
                    self.raw(", ");
                    self.emit_expression_prec(options, P_ASSIGN);
                }
                self.raw(")");
            }
            Expression::Meta(meta) => match meta {
                MetaProperty::NewTarget => self.raw("new.target"),
                MetaProperty::ImportMeta => self.raw("import.meta"),
            },
            Expression::JsxElement(element) => self.emit_jsx_element(element),
            Expression::JsxSelfClosingElement(element) => {
                self.emit_jsx_self_closing_element(element);
            }
            Expression::JsxFragment(fragment) => self.emit_jsx_fragment(fragment),
            Expression::Missing(_) => {
                self.diag_here(
                    codes::MISSING_EXPRESSION,
                    "cannot emit a missing expression node",
                );
                self.raw("void 0");
            }
        }
    }

    pub(super) fn emit_jsx_element(&mut self, element: &JsxElement) {
        self.emit_jsx_opening_element(element.opening.data());
        self.emit_jsx_children(&element.children);
        self.emit_jsx_closing_element(element.closing.data());
    }

    pub(super) fn emit_jsx_self_closing_element(&mut self, element: &JsxSelfClosingElement) {
        self.raw("<");
        self.emit_jsx_element_name(&element.name);
        self.emit_jsx_attributes(&element.attributes);
        if element.attributes.is_empty() {
            self.raw(" ");
        }
        self.raw("/>");
    }

    pub(super) fn emit_jsx_opening_element(&mut self, element: &JsxOpeningElement) {
        self.raw("<");
        self.emit_jsx_element_name(&element.name);
        self.emit_jsx_attributes(&element.attributes);
        self.raw(">");
    }

    pub(super) fn emit_jsx_closing_element(&mut self, element: &JsxClosingElement) {
        self.raw("</");
        self.emit_jsx_element_name(&element.name);
        self.raw(">");
    }

    pub(super) fn emit_jsx_fragment(&mut self, fragment: &JsxFragment) {
        self.raw("<>");
        self.emit_jsx_children(&fragment.children);
        self.raw("</>");
    }

    pub(super) fn emit_jsx_element_name(&mut self, name: &JsxElementName) {
        match name {
            JsxElementName::Identifier(identifier) => self.emit_ident(identifier),
            JsxElementName::Member(member) => {
                self.emit_jsx_element_name(&member.object);
                self.raw(".");
                self.emit_ident(&member.property);
            }
            JsxElementName::Namespace(name) => {
                self.emit_ident(&name.namespace);
                self.raw(":");
                self.emit_ident(&name.name);
            }
        }
    }

    pub(super) fn emit_jsx_attributes(&mut self, attributes: &[JsxAttributeItem]) {
        for entry in attributes {
            self.raw(" ");
            match entry {
                JsxAttributeItem::Attribute(attribute) => {
                    self.emit_jsx_attribute(attribute.data());
                }
                JsxAttributeItem::Spread(spread) => {
                    self.raw("{...");
                    self.emit_expression_prec(&spread.data().expression, P_ASSIGN);
                    self.raw("}");
                }
            }
        }
    }

    pub(super) fn emit_jsx_attribute(&mut self, attribute: &JsxAttribute) {
        match &attribute.name {
            JsxAttributeName::Identifier(name) => self.emit_ident(name),
            JsxAttributeName::Namespace(name) => {
                self.emit_ident(&name.namespace);
                self.raw(":");
                self.emit_ident(&name.name);
            }
        }
        let Some(initializer) = &attribute.initializer else {
            return;
        };
        self.raw("=");
        match initializer {
            JsxAttributeInitializer::String(string) => self.emit_string(string),
            JsxAttributeInitializer::Expression(expression) => {
                self.emit_jsx_expression(expression.data(), expression.range());
            }
        }
    }

    pub(super) fn emit_jsx_children(&mut self, children: &[JsxChild]) {
        for child in children {
            match child {
                JsxChild::Text(text) => self.emit_token(text.data().token()),
                JsxChild::ExpressionContainer(expression) => {
                    self.emit_jsx_expression(expression.data(), expression.range());
                }
                JsxChild::Spread(spread) => {
                    self.raw("{...");
                    self.emit_expression_prec(&spread.data().expression, P_ASSIGN);
                    self.raw("}");
                }
                JsxChild::Element(element) => self.emit_expression_prec(element, P_PRIMARY),
            }
        }
    }

    pub(super) fn emit_jsx_expression(
        &mut self,
        expression: &JsxExpressionContainer,
        range: TextRange,
    ) {
        self.raw("{");
        if let Some(inner) = &expression.expression {
            if self.jsx_container_has_spread(range, inner.range()) {
                self.raw("...");
            }
            self.emit_expression_prec(inner, 0);
        }
        self.raw("}");
    }

    pub(super) fn jsx_container_has_spread(
        &self,
        container: TextRange,
        expression: TextRange,
    ) -> bool {
        let Ok(start) = self.source.utf16_to_byte(container.start()) else {
            return false;
        };
        let Ok(end) = self.source.utf16_to_byte(expression.start()) else {
            return false;
        };
        self.source
            .as_str()
            .get(start..end)
            .is_some_and(|prefix| prefix.contains("..."))
    }

    pub(super) fn emit_ident_expression(&mut self, ident: &IdentifierNode) {
        let range = ident.range();
        if let Some(text) = self.generated_text(ident.id()).map(str::to_owned) {
            self.raw_mapped(&text, range);
            return;
        }
        if let Some(name) = self.temp_name(ident) {
            self.raw_mapped(&name, range);
            return;
        }
        let Some(text) = self.text(ident.data().token()) else {
            self.diag(
                codes::UNRESOLVED_TOKEN,
                "token text is not a valid slice of the source",
                range,
            );
            return;
        };
        if let Some(member) = self.enum_facts.member_use(ident.id()) {
            let enum_name = self.model.symbol(member.enum_symbol()).name().to_owned();
            self.raw_mapped(&enum_name, range);
            self.raw("[");
            self.emit_enum_string(member.name());
            self.raw("]");
            return;
        }
        self.raw_mapped(text, range);
    }

    pub(super) fn numeric_radix(digits: &str) -> (u32, &str) {
        if let Some(body) = digits
            .strip_prefix("0x")
            .or_else(|| digits.strip_prefix("0X"))
        {
            (16, body)
        } else if let Some(body) = digits
            .strip_prefix("0b")
            .or_else(|| digits.strip_prefix("0B"))
        {
            (2, body)
        } else if let Some(body) = digits
            .strip_prefix("0o")
            .or_else(|| digits.strip_prefix("0O"))
        {
            (8, body)
        } else {
            (10, digits)
        }
    }

    pub(super) fn legacy_octal_value(digits: &str) -> Option<String> {
        let body = digits.strip_prefix('0')?;
        if body.is_empty() || !body.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if body.bytes().any(|b| b == b'8' || b == b'9') {
            return digits.parse::<f64>().ok().map(Self::format_js_number);
        }
        Self::decimal_from_base(body, 8)
    }

    pub(super) fn decimal_from_base(body: &str, radix: u32) -> Option<String> {
        if body.is_empty() {
            return Some("0".to_owned());
        }
        let mut limbs: Vec<u32> = Vec::new();
        for digit in body.chars() {
            let mut carry = u64::from(digit.to_digit(radix)?);
            for limb in limbs.iter_mut() {
                let unit = u64::from(*limb) * u64::from(radix) + carry;
                *limb = u32::try_from(unit % 1_000_000_000)
                    .expect("a remainder below one billion fits u32");
                carry = unit / 1_000_000_000;
            }
            while carry > 0 {
                limbs.push(
                    u32::try_from(carry % 1_000_000_000)
                        .expect("a remainder below one billion fits u32"),
                );
                carry /= 1_000_000_000;
            }
        }
        while limbs.len() > 1 && limbs.last() == Some(&0) {
            limbs.pop();
        }
        match limbs.pop() {
            Some(top) => {
                let mut text = top.to_string();
                for limb in limbs.iter().rev() {
                    text.push_str(&format!("{limb:09}"));
                }
                Some(text)
            }
            None => Some("0".to_owned()),
        }
    }

    pub(super) fn digits_to_f64(body: &str, radix: u32) -> Option<f64> {
        let mut value = 0.0;
        for digit in body.chars() {
            value = value * f64::from(radix) + f64::from(digit.to_digit(radix)?);
        }
        Some(value)
    }

    pub(super) fn format_js_integer(value: f64) -> String {
        if value.is_infinite() {
            return "Infinity".to_owned();
        }
        if value.abs() < 1e21 {
            return format!("{value:.0}");
        }
        let rendered = format!("{value:e}");
        match rendered.find('e') {
            Some(index) => {
                let (mantissa, exponent) = rendered.split_at(index);
                if exponent.starts_with("e-") {
                    rendered
                } else {
                    format!("{mantissa}e+{}", &exponent[1..])
                }
            }
            None => rendered,
        }
    }

    pub(super) fn format_js_number(value: f64) -> String {
        if value.is_nan() {
            return "NaN".to_owned();
        }
        if value == f64::INFINITY {
            return "Infinity".to_owned();
        }
        if value == f64::NEG_INFINITY {
            return "-Infinity".to_owned();
        }
        if value == 0.0 {
            return "0".to_owned();
        }
        if value.abs() >= 1e-6 && value.abs() < 1e21 {
            return value.to_string();
        }
        let rendered = format!("{:e}", value);
        match rendered.find('e') {
            Some(index) => {
                let (mantissa, exponent) = rendered.split_at(index);
                if exponent.starts_with("e-") {
                    rendered
                } else {
                    format!("{mantissa}e+{}", &exponent[1..])
                }
            }
            None => rendered,
        }
    }

    pub(super) fn normalize_bigint_literal(text: &str) -> Option<String> {
        let digits = text.strip_suffix('n').unwrap_or(text);
        let plain = digits.replace('_', "");
        let (radix, body) = Self::numeric_radix(&plain);
        let body = if body.is_empty() { "0" } else { body };
        let mut normalized = if radix == 16 {
            format!("0x{}", body.to_ascii_lowercase())
        } else {
            Self::decimal_from_base(body, radix)?
        };
        normalized.push('n');
        (normalized != text).then_some(normalized)
    }

    pub(super) fn normalize_number_literal(text: &str, target: ScriptTarget) -> Option<String> {
        let plain = text.replace('_', "");
        if let Some(legacy) = Self::legacy_octal_value(&plain) {
            return Some(legacy);
        }
        let separated = plain.len() != text.len();
        let (radix, body) = Self::numeric_radix(&plain);
        let needs = (radix == 2 || radix == 8) && target < ScriptTarget::Es2015
            || separated && target < ScriptTarget::Es2021;
        if !needs {
            return None;
        }
        if radix == 10 {
            if plain.is_empty() {
                return None;
            }
            match plain.parse::<f64>() {
                Ok(value) => {
                    let normalized = Self::format_js_number(value);
                    (normalized != text).then_some(normalized)
                }
                Err(_) => (plain != text).then_some(plain),
            }
        } else {
            if body.is_empty() || body.chars().any(|digit| digit.to_digit(radix).is_none()) {
                return (plain != text).then_some(plain);
            }
            Self::digits_to_f64(body, radix)
                .map(Self::format_js_integer)
                .filter(|normalized| normalized != text)
        }
    }

    pub(super) fn emit_normalized_token(
        &mut self,
        token: &Token,
        range: TextRange,
        normalized: Option<String>,
    ) {
        match normalized {
            Some(text) => self.raw_mapped(&text, range),
            None => self.emit_token(token),
        }
    }

    pub(super) fn emit_literal(&mut self, literal: &Literal) {
        if let Literal::String(node) = literal
            && self.generated_text(node.id()).is_some()
        {
            self.emit_string(node);
            return;
        }
        let generated = match literal {
            Literal::String(node) => self.generated_text(node.id()),
            Literal::Number(node) => self.generated_text(node.id()),
            Literal::BigInt(node) => self.generated_text(node.id()),
            Literal::Boolean(node) => self.generated_text(node.id()),
            Literal::Null(node) => self.generated_text(node.id()),
            Literal::Regex(node) => self.generated_text(node.id()),
        }
        .map(str::to_owned);
        if let Some(text) = generated {
            let range = literal_range(literal);
            self.raw_mapped(&text, range);
            return;
        }
        match literal {
            Literal::String(node) => self.emit_token(node.data().token()),
            Literal::Number(node) => {
                let token = node.data().token();
                let normalized = self
                    .text(token)
                    .and_then(|text| Self::normalize_number_literal(text, self.options.target));
                self.emit_normalized_token(token, node.range(), normalized);
            }
            Literal::BigInt(node) => {
                let token = node.data().token();
                let normalized = self.text(token).and_then(Self::normalize_bigint_literal);
                self.emit_normalized_token(token, node.range(), normalized);
            }
            Literal::Boolean(node) => self.emit_token(node.data().token()),
            Literal::Null(node) => match self.text(node.data().token()) {
                Some(text) if !text.is_empty() => self.raw_mapped(text, node.range()),
                _ => self.raw("null"),
            },
            Literal::Regex(node) => self.emit_token(node.data().token()),
        }
    }
    pub(super) fn emit_template(&mut self, template: &TemplateLiteral) {
        if template.elements.is_empty() {
            return;
        }
        self.emit_token(template.elements[0].data().token());
        for (index, expression) in template.expressions.iter().enumerate() {
            self.emit_expression_prec(expression, 0);
            if let Some(element) = template.elements.get(index + 1) {
                self.emit_token(element.data().token());
            }
        }
    }

    pub(super) fn emit_array(&mut self, array: &ArrayLiteral, id: NodeId) {
        let range = self.anchor;
        self.raw_mapped_char("[", range, '[', 1);
        if self
            .expanded_sequences
            .is_some_and(|expanded| expanded.contains(&id))
        {
            self.newline();
            self.indent += 1;
            let count = array.elements.len();
            for (index, element) in array.elements.iter().enumerate() {
                self.emit_array_element(element);
                if index + 1 < count {
                    self.raw(",");
                }
                self.newline();
            }
            self.indent -= 1;
            self.raw_mapped_char_end("]", range, ']');
            return;
        }
        let elements = &array.elements;
        let mut cursor = Utf16Pos::new(range.start().get().saturating_add(1));
        for (index, element) in elements.iter().enumerate() {
            let element_range = array_element_range(element);
            if index > 0 {
                let limit = element_range.map_or(range.end(), |r| r.start());
                cursor = self.mapped_list_separator_from(cursor, limit);
            }
            self.emit_array_element(element);
            if let Some(element_range) = element_range {
                cursor = element_range.end();
            }
        }
        if matches!(elements.last(), Some(ArrayElement::Elision)) {
            self.raw_mapped_char_end(",", range, ',');
        }
        self.raw_mapped_char_end("]", range, ']');
    }

    pub(super) fn emit_array_element(&mut self, element: &ArrayElement) {
        match element {
            ArrayElement::Expression(expression) => {
                self.emit_expression_prec(expression, P_ASSIGN);
            }
            ArrayElement::Spread(spread) => {
                self.raw_mapped_char("...", spread.argument.range(), '.', 3);
                self.emit_expression_prec(&spread.argument, P_ASSIGN);
            }
            ArrayElement::Elision => {}
            ArrayElement::Missing(_) => {
                self.diag_here(
                    codes::MISSING_ELEMENT,
                    "cannot emit a missing array element",
                );
            }
        }
    }

    pub(super) fn emit_object(&mut self, object: &ObjectLiteral, id: NodeId, range: TextRange) {
        if object.members.is_empty() {
            self.raw("{}");
            return;
        }
        // Preservation: members authored on one line join with `, `.
        // Synthesized or multi-line-authored objects take the expanded path.
        if self.takes_alternate_layout(id) || self.preserves_single_line(id, range) {
            self.raw("{ ");
            let count = object.members.len();
            for (index, member) in object.members.iter().enumerate() {
                self.emit_object_member(member.data());
                if index + 1 < count {
                    self.raw(",");
                }
                self.raw(" ");
            }
            self.raw("}");
            return;
        }
        self.raw("{");
        self.newline();
        self.indent += 1;
        let count = object.members.len();
        for (index, member) in object.members.iter().enumerate() {
            self.queue_member_comments(member.range().start());
            self.emit_object_member(member.data());
            self.pending_comments.clear();
            if index + 1 < count {
                self.raw(",");
            }
            self.newline();
        }
        self.indent -= 1;
        self.raw("}");
    }

    pub(super) fn emit_object_member(&mut self, member: &ObjectMember) {
        match member {
            ObjectMember::Property(property) => {
                if property.shorthand && matches!(property.name, PropertyName::Identifier(_)) {
                    self.emit_property_name(&property.name);
                } else {
                    self.emit_property_name(&property.name);
                    self.raw(": ");
                    self.emit_expression_prec(&property.value, P_ASSIGN);
                }
            }
            ObjectMember::Method(method) => self.emit_object_method(method),
            ObjectMember::Spread(spread) => {
                self.raw("...");
                self.emit_expression_prec(&spread.argument, P_ASSIGN);
            }
            ObjectMember::Missing(_) => {
                self.diag_here(codes::MISSING_MEMBER, "cannot emit a missing object member");
            }
        }
    }

    pub(super) fn emit_object_method(&mut self, method: &ObjectMethod) {
        match method.modifier {
            PropertyModifier::Get => self.raw("get "),
            PropertyModifier::Set => self.raw("set "),
            PropertyModifier::None => {
                if method.function.is_async {
                    self.raw("async ");
                }
                if method.function.is_generator {
                    self.raw("*");
                }
            }
        }
        self.emit_property_name(&method.name);
        let temp_scope = self.open_param_temp_scope(&method.function.parameters);
        self.emit_params_js(&method.function.parameters, self.anchor);
        self.raw(" ");
        self.emit_function_body_js(method.function.body.as_ref());
        if temp_scope {
            self.close_param_temp_scope();
        }
    }

    pub(super) fn emit_property_name(&mut self, name: &PropertyName) {
        match name {
            PropertyName::Identifier(ident) => self.emit_ident(ident),
            PropertyName::Private(private) => self.emit_token(private.data().token()),
            PropertyName::String(string) => self.emit_string(string),
            PropertyName::Number(number) => {
                let token = number.data().token();
                let normalized = self.text(token).and_then(|text| {
                    if text.ends_with('n') {
                        Self::normalize_bigint_literal(text)
                    } else {
                        Self::normalize_number_literal(text, self.options.target)
                    }
                });
                self.emit_normalized_token(token, number.range(), normalized);
            }
            PropertyName::Computed(expression) => {
                self.raw("[");
                self.emit_expression_prec(expression, P_ASSIGN);
                self.raw("]");
            }
            PropertyName::Missing(_) => {
                self.diag_here(
                    codes::MISSING_PROPERTY_NAME,
                    "cannot emit a missing property name",
                );
            }
        }
    }

    pub(super) fn emit_access_chain(&mut self, expression: &Expr) {
        let outer = self.anchor;
        let mut links: SmallVec<[&Expr; 8]> = SmallVec::new();
        links.push(expression);
        let mut current = expression;
        while let Some(inner) = access_link_object(current) {
            if !self.prints_as_access_link(inner) {
                break;
            }
            links.push(inner);
            current = inner;
        }
        self.anchor = if links.len() == 1 {
            outer
        } else {
            current.range()
        };
        match current.data() {
            Expression::Call(call) => self.emit_expression_prec(&call.callee, P_CALL_MEMBER),
            Expression::Member(member) => self.emit_member_object(member),
            _ => {}
        }
        for (index, link) in links.iter().enumerate().rev() {
            self.anchor = if index == 0 { outer } else { link.range() };
            match link.data() {
                Expression::Call(call) => self.emit_call_arguments(call),
                Expression::Member(member) => self.emit_member_property(member),
                _ => {}
            }
        }
        self.anchor = outer;
    }

    pub(super) fn prints_as_access_link(&self, expression: &Expr) -> bool {
        matches!(
            expression.data(),
            Expression::Call(_) | Expression::Member(_)
        ) && self.enum_facts.const_use(expression.id()).is_none()
            && !self
                .jsx_plan
                .is_some_and(|plan| plan.expression_desugars.contains_key(&expression.id()))
    }

    pub(super) fn emit_call_arguments(&mut self, call: &CallExpression) {
        let range = self.anchor;
        let open_pos = self
            .source_pos_of(
                TextRange::new(call.callee.range().end(), range.end()).unwrap_or(range),
                '(',
            )
            .unwrap_or(range.end());
        if call.optional {
            self.raw_mapped_token("?.(", open_pos, 2);
        } else {
            self.raw_mapped_token("(", open_pos, 1);
        }
        let open_end =
            Utf16Pos::new(
                open_pos
                    .get()
                    .saturating_add(if call.optional { 2 } else { 1 }),
            );
        let close_pos = self.source_pos_of_last(range, ')').unwrap_or(range.end());
        self.emit_arguments(&call.arguments, open_end, close_pos);
        self.raw_mapped_token(")", close_pos, 1);
    }

    pub(super) fn emit_new(&mut self, new: &NewExpression) {
        let range = self.anchor;
        let new_pos = self.source_pos_of(range, 'n').unwrap_or(range.start());
        self.raw_mapped_token("new ", new_pos, 3);
        let callee = self.unwrap_expression(&new.callee);
        let wrap = matches!(callee.data(), Expression::Call(_)) || self.chain_has_optional(callee);
        if wrap {
            self.raw("(");
            self.emit_expression_prec(callee, 0);
            self.raw(")");
        } else {
            self.emit_expression_prec(callee, P_CALL_MEMBER);
        }
        let open_pos = self.source_pos_of(
            TextRange::new(callee.range().end(), range.end()).unwrap_or(range),
            '(',
        );
        let authored = range.end() <= self.authored_len;
        if authored && new.arguments.is_empty() && open_pos.is_none() {
            return;
        }
        let open_pos = open_pos.unwrap_or(callee.range().end());
        self.raw_mapped_token("(", open_pos, 1);
        let open_end = Utf16Pos::new(open_pos.get().saturating_add(1));
        let close_pos = self.source_pos_of_last(range, ')').unwrap_or(range.end());
        self.emit_arguments(&new.arguments, open_end, close_pos);
        self.raw_mapped_token(")", close_pos, 1);
    }

    pub(super) fn emit_arguments(
        &mut self,
        arguments: &[CallArgument],
        open_end: Utf16Pos,
        close_start: Utf16Pos,
    ) {
        if arguments.is_empty() {
            self.emit_empty_paren_comments(open_end, close_start);
            return;
        }
        let mut previous_end: Option<Utf16Pos> = None;
        for (index, argument) in arguments.iter().enumerate() {
            let argument_range = call_argument_range(argument);
            if index > 0 {
                match (previous_end, argument_range) {
                    (Some(end), Some(next)) => {
                        self.emit_trailing_element_comments(end);
                        self.emit_list_break_before(end, next.start(), ',');
                        self.mapped_list_separator_from(end, next.start());
                    }
                    (Some(end), None) => self.raw_mapped_pos(", ", end),
                    (None, _) => {}
                }
            }
            if let Some(range) = argument_range {
                self.emit_leading_element_comments(range.start());
            }
            match argument {
                CallArgument::Expression(expression) => {
                    self.emit_expression_prec(expression, P_ASSIGN);
                }
                CallArgument::Spread(spread) => {
                    self.raw_mapped_char("...", spread.argument.range(), '.', 3);
                    self.emit_expression_prec(&spread.argument, P_ASSIGN);
                }
                CallArgument::Missing(_) => {
                    self.diag_here(
                        codes::MISSING_ELEMENT,
                        "cannot emit a missing call argument",
                    );
                }
            }
            previous_end = argument_range.map(|range| range.end());
        }
        if let Some(end) = previous_end {
            self.emit_trailing_element_comments(end);
            self.emit_list_break_before(end, close_start, ')');
        }
    }

    pub(super) fn emit_member_object(&mut self, member: &MemberExpression) {
        let dotted = !matches!(member.property, MemberProperty::Computed(_));
        self.emit_access_object(&member.object, dotted);
    }

    /// The object of a property access: an integer literal gets the extra dot
    /// (`1..foo`) and a `new` without arguments its own parentheses
    /// (`(new A).foo`), unless the source already wrote parentheses.
    pub(super) fn emit_access_object(&mut self, object: &Expr, dotted: bool) {
        let inner = self.unwrap_expression(object);
        if self.starts_parenthesized(object) {
            self.emit_expression_prec(object, P_CALL_MEMBER);
            return;
        }
        match inner.data() {
            Expression::Literal(Literal::Number(literal)) if dotted => {
                if self.generated_text(literal.id()).is_some() {
                    self.raw("(");
                    self.emit_expression_prec(object, 0);
                    self.raw(")");
                } else {
                    self.emit_expression_prec(object, P_CALL_MEMBER);
                    if self
                        .text(literal.data().token())
                        .is_some_and(Self::integer_needs_extra_dot)
                    {
                        self.raw(".");
                    }
                }
            }
            Expression::New(new) if self.new_prints_without_arguments(new, inner.range()) => {
                self.raw("(");
                self.emit_expression_prec(object, 0);
                self.raw(")");
            }
            _ => self.emit_expression_prec(object, P_CALL_MEMBER),
        }
    }

    pub(super) fn integer_needs_extra_dot(text: &str) -> bool {
        let lower = text.to_ascii_lowercase();
        !(lower.starts_with("0x")
            || lower.starts_with("0b")
            || lower.starts_with("0o")
            || lower.contains('.')
            || lower.contains('e'))
    }

    pub(super) fn new_prints_without_arguments(
        &self,
        new: &NewExpression,
        range: TextRange,
    ) -> bool {
        let callee = self.unwrap_expression(&new.callee);
        let open_pos = self.source_pos_of(
            TextRange::new(callee.range().end(), range.end()).unwrap_or(range),
            '(',
        );
        range.end() <= self.authored_len && new.arguments.is_empty() && open_pos.is_none()
    }

    pub(super) fn emit_member_property(&mut self, member: &MemberExpression) {
        let range = self.anchor;
        match &member.property {
            MemberProperty::Named(name) => {
                let dot_pos = self
                    .source_pos_of(
                        TextRange::new(member.object.range().end(), name.range().start())
                            .unwrap_or(self.anchor),
                        '.',
                    )
                    .unwrap_or(name.range().start());
                self.raw_mapped_token(if member.optional { "?." } else { "." }, dot_pos, 1);
                self.emit_ident(name);
            }
            MemberProperty::Private(private) => {
                let dot_pos = self
                    .source_pos_of(
                        TextRange::new(member.object.range().end(), range.end()).unwrap_or(range),
                        '.',
                    )
                    .unwrap_or(range.end());
                self.raw_mapped_token(if member.optional { "?." } else { "." }, dot_pos, 1);
                self.emit_token(private.data().token());
            }
            MemberProperty::Computed(expression) => {
                let bracket_pos = self
                    .source_pos_of(
                        TextRange::new(member.object.range().end(), expression.range().start())
                            .unwrap_or(range),
                        '[',
                    )
                    .unwrap_or(expression.range().start());
                self.raw_mapped_token(if member.optional { "?.[" } else { "[" }, bracket_pos, 1);
                self.emit_expression_prec(expression, 0);
                let close_pos = self.source_pos_of_last(range, ']').unwrap_or(range.end());
                self.raw_mapped_token("]", close_pos, 1);
            }
        }
    }

    pub(super) fn emit_yield(&mut self, expression: &YieldExpression) {
        let range = self.anchor;
        let yield_pos = self.source_pos_of(range, 'y').unwrap_or(range.start());
        self.raw_mapped_token("yield", yield_pos, 5);
        if expression.delegate {
            let star_pos = self
                .source_pos_of(
                    TextRange::new(Utf16Pos::new(yield_pos.get() + 5), range.end())
                        .unwrap_or(range),
                    '*',
                )
                .unwrap_or(range.end());
            self.raw_mapped_token("*", star_pos, 1);
        }
        if let Some(argument) = &expression.argument {
            self.raw(" ");
            self.emit_expression_prec(argument, P_ASSIGN);
        }
    }

    pub(super) fn emit_unary(&mut self, unary: &UnaryExpression) {
        let range = self.anchor;
        let (text, anchor_char, width): (&str, char, usize) = match unary.operator {
            UnaryOperator::Typeof => ("typeof ", 't', 6),
            UnaryOperator::Void => ("void ", 'v', 4),
            UnaryOperator::Delete => ("delete ", 'd', 6),
            UnaryOperator::Plus => ("+", '+', 1),
            UnaryOperator::Minus => ("-", '-', 1),
            UnaryOperator::Not => ("!", '!', 1),
            UnaryOperator::BitNot => ("~", '~', 1),
        };
        let keyword = text.strip_suffix(' ').unwrap_or(text);
        let op_pos = self
            .source_pos_of(range, anchor_char)
            .unwrap_or(range.start());
        self.raw_mapped_token(keyword, op_pos, width);
        if text != keyword {
            self.raw(" ");
        }
        if matches!(unary.operator, UnaryOperator::Plus | UnaryOperator::Minus)
            && self.needs_unary_space(&unary.argument)
        {
            self.raw(" ");
        }
        self.emit_expression_prec(&unary.argument, P_UNARY);
    }

    pub(super) fn needs_unary_space(&self, argument: &Expr) -> bool {
        match self.unwrap_expression(argument).data() {
            Expression::Unary(inner) => {
                matches!(inner.operator, UnaryOperator::Plus | UnaryOperator::Minus)
            }
            Expression::Update(inner) => inner.prefix,
            _ => false,
        }
    }

    pub(super) fn emit_update(&mut self, update: &UpdateExpression) {
        let range = self.anchor;
        let operator = match update.operator {
            UpdateOperator::Increment => "++",
            UpdateOperator::Decrement => "--",
        };
        let anchor_char = operator.chars().next().unwrap_or('+');
        if update.prefix {
            let op_pos = self
                .source_pos_of(range, anchor_char)
                .unwrap_or(range.start());
            self.raw_mapped_token(operator, op_pos, 2);
            self.emit_assignment_target(&update.argument);
        } else {
            self.emit_assignment_target(&update.argument);
            let op_pos = self
                .source_pos_of_last(range, anchor_char)
                .unwrap_or(range.end());
            self.raw_mapped_token(operator, op_pos, 2);
        }
    }

    pub(super) fn emit_binary(&mut self, binary: &BinaryExpression) {
        if matches!(binary.operator, BinaryOperator::Exponentiate) {
            self.emit_exponentiate(binary);
            return;
        }
        self.emit_binary_chain(binary);
    }
}
