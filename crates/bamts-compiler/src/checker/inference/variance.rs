use std::collections::HashSet;

use super::{
    CandidateFreshness, FunctionSignature, InferenceContext, OCCURS_CONTRAVARIANT,
    OCCURS_COVARIANT, ObjectType, SymbolId, Type, TypeId, Variance,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum VarianceTarget {
    Alias(SymbolId),
    Class(SymbolId),
}

impl<'table> InferenceContext<'table> {
    /// Infers through two applications of the same generic alias by
    /// tallying each alias parameter's variance in the alias template
    /// and pairing the written arguments at the composed variance.
    /// Returns false when the tally is unavailable (no template, an
    /// opaque error template, or an argument list that does not match
    /// the declared parameters), leaving the structural walk in place.
    pub(super) fn infer_matching_alias_arguments(
        &mut self,
        parameter_type: TypeId,
        argument_type: TypeId,
        variance: Variance,
        freshness: CandidateFreshness,
        source: u32,
    ) -> bool {
        let Type::AppliedAlias {
            symbol: parameter_symbol,
            arguments: parameter_arguments,
        } = self.table.get(parameter_type).clone()
        else {
            return false;
        };
        let Type::AppliedAlias {
            symbol: argument_symbol,
            arguments: argument_arguments,
        } = self.table.get(argument_type).clone()
        else {
            return false;
        };
        if parameter_symbol != argument_symbol
            || parameter_arguments.len() != argument_arguments.len()
        {
            return false;
        }
        let parameters = self.table.alias_type_parameters(parameter_symbol);
        if parameters.is_empty() || parameters.len() != parameter_arguments.len() {
            return false;
        }
        let mut target_stack = Vec::new();
        let (Some(masks), _) = self.alias_parameter_variances(parameter_symbol, &mut target_stack)
        else {
            return false;
        };
        for ((parameter_argument, argument_argument), mask) in parameter_arguments
            .iter()
            .zip(&argument_arguments)
            .zip(masks.iter())
        {
            if mask & OCCURS_COVARIANT != 0 {
                self.infer_types(
                    *parameter_argument,
                    *argument_argument,
                    false,
                    variance,
                    freshness,
                    source,
                );
            }
            if mask & OCCURS_CONTRAVARIANT != 0 {
                self.infer_types(
                    *parameter_argument,
                    *argument_argument,
                    false,
                    variance.flipped(),
                    freshness,
                    source,
                );
            }
        }
        true
    }

    /// Tallies covariant/contravariant occurrences of one alias's type
    /// parameters in its template. Nested alias and generic interface/class
    /// applications compose the nested parameter's tally with the position
    /// variance; a recursive application tallies its arguments at the current
    /// position. Only cycle-free tallies (`!saw_cycle`) are memoized per
    /// inference session so diamond type graphs run in linear time without
    /// caching entry-point-dependent recursive fallbacks.
    pub(super) fn alias_parameter_variances(
        &mut self,
        symbol: SymbolId,
        target_stack: &mut Vec<VarianceTarget>,
    ) -> (Option<Vec<u8>>, bool) {
        if let Some(cached) = self.alias_variance_cache.get(&symbol) {
            return (cached.clone(), false);
        }
        let parameters = self.table.alias_type_parameters(symbol).to_vec();
        if parameters.is_empty() {
            self.alias_variance_cache.insert(symbol, None);
            return (None, false);
        }
        let Some(template) = self.table.alias_variance_template_raw(symbol) else {
            self.alias_variance_cache.insert(symbol, None);
            return (None, false);
        };
        if matches!(self.table.get(template), Type::Error) {
            self.alias_variance_cache.insert(symbol, None);
            return (None, false);
        }

        let mut masks = vec![0_u8; parameters.len()];
        let mut visiting = HashSet::new();
        let mut saw_cycle = false;
        target_stack.push(VarianceTarget::Alias(symbol));
        self.tally_alias_occurrences(
            template,
            Variance::Covariant,
            false,
            &parameters,
            &mut masks,
            &mut visiting,
            target_stack,
            &mut saw_cycle,
        );
        target_stack.pop();
        for mask in &mut masks {
            if *mask == 0 {
                *mask = OCCURS_COVARIANT;
            }
        }
        let cancelled = self
            .cancel
            .as_ref()
            .is_some_and(|token| token.is_cancelled());
        if !cancelled && !saw_cycle {
            self.alias_variance_cache
                .insert(symbol, Some(masks.clone()));
        }
        (Some(masks), saw_cycle)
    }

    pub(super) fn class_parameter_variances(
        &mut self,
        symbol: SymbolId,
        target_stack: &mut Vec<VarianceTarget>,
    ) -> (Option<Vec<u8>>, bool) {
        if let Some(cached) = self.class_variance_cache.get(&symbol) {
            return (cached.clone(), false);
        }
        let parameters = self.table.class_type_parameters(symbol).to_vec();
        if parameters.is_empty() {
            self.class_variance_cache.insert(symbol, None);
            return (None, false);
        }
        let Some(template) = self.table.class_template_raw(symbol) else {
            self.class_variance_cache.insert(symbol, None);
            return (None, false);
        };
        if matches!(self.table.get(template), Type::Error) {
            self.class_variance_cache.insert(symbol, None);
            return (None, false);
        }

        let mut masks = vec![0_u8; parameters.len()];
        let mut visiting = HashSet::new();
        let mut saw_cycle = false;
        target_stack.push(VarianceTarget::Class(symbol));
        self.tally_alias_occurrences(
            template,
            Variance::Covariant,
            true,
            &parameters,
            &mut masks,
            &mut visiting,
            target_stack,
            &mut saw_cycle,
        );
        target_stack.pop();
        for mask in &mut masks {
            if *mask == 0 {
                *mask = OCCURS_COVARIANT;
            }
        }
        let cancelled = self
            .cancel
            .as_ref()
            .is_some_and(|token| token.is_cancelled());
        if !cancelled && !saw_cycle {
            self.class_variance_cache
                .insert(symbol, Some(masks.clone()));
        }
        (Some(masks), saw_cycle)
    }

    fn tally_signature_children(
        signature: &FunctionSignature,
        variance: Variance,
        bivariant_parameters: bool,
        children: &mut Vec<(TypeId, Variance)>,
    ) {
        for parameter in signature.parameters() {
            if bivariant_parameters {
                children.push((parameter.type_id(), variance));
            }
            children.push((parameter.type_id(), variance.flipped()));
        }
        children.push((signature.return_type(), variance));
    }

    fn tally_method_member_children(
        &self,
        type_id: TypeId,
        variance: Variance,
        children: &mut Vec<(TypeId, Variance)>,
    ) {
        match self.table.get(type_id) {
            Type::Function(signature) => {
                Self::tally_signature_children(signature, variance, true, children);
            }
            Type::Intersection(members) | Type::Union(members) => {
                for &member in members {
                    self.tally_method_member_children(member, variance, children);
                }
            }
            _ => children.push((type_id, variance)),
        }
    }

    fn tally_object_children(
        &self,
        object: &ObjectType,
        variance: Variance,
        class_member_methods_bivariant: bool,
        children: &mut Vec<(TypeId, Variance)>,
    ) {
        for property in &object.properties {
            if class_member_methods_bivariant && property.is_method() {
                self.tally_method_member_children(property.type_id(), variance, children);
            } else {
                children.push((property.type_id(), variance));
            }
        }
        for signature in &object.call_signatures {
            Self::tally_signature_children(signature, variance, false, children);
        }
        for entry in &object.construct_signatures {
            Self::tally_signature_children(&entry.signature, variance, false, children);
        }
        for index_signature in &object.index_signatures {
            for parameter in &index_signature.parameters {
                children.push((parameter.type_id(), variance.flipped()));
            }
            children.push((index_signature.value_type, variance));
        }
        if let Some(generator_return) = object.generator_return {
            children.push((generator_return, variance));
        }
        if let Some(iterator) = &object.iterator_property {
            if class_member_methods_bivariant && iterator.is_method() {
                self.tally_method_member_children(iterator.type_id(), variance, children);
            } else {
                children.push((iterator.type_id(), variance));
            }
        }
        if let Some(iterator) = &object.async_iterator_property {
            if class_member_methods_bivariant && iterator.is_method() {
                self.tally_method_member_children(iterator.type_id(), variance, children);
            } else {
                children.push((iterator.type_id(), variance));
            }
        }
    }

    fn nested_target_argument_children(
        &mut self,
        target: VarianceTarget,
        arguments: &[TypeId],
        variance: Variance,
        target_stack: &mut Vec<VarianceTarget>,
        saw_cycle: &mut bool,
    ) -> Vec<(TypeId, Variance)> {
        let mut children = Vec::new();
        let nested_masks = if target_stack.contains(&target) {
            *saw_cycle = true;
            None
        } else {
            let (masks, nested_saw_cycle) = match target {
                VarianceTarget::Alias(symbol) => {
                    self.alias_parameter_variances(symbol, target_stack)
                }
                VarianceTarget::Class(symbol) => {
                    self.class_parameter_variances(symbol, target_stack)
                }
            };
            *saw_cycle |= nested_saw_cycle;
            masks
        };
        match nested_masks {
            Some(nested_masks) if nested_masks.len() == arguments.len() => {
                for (argument, mask) in arguments.iter().zip(nested_masks.iter()) {
                    if mask & OCCURS_COVARIANT != 0 {
                        children.push((*argument, variance));
                    }
                    if mask & OCCURS_CONTRAVARIANT != 0 {
                        children.push((*argument, variance.flipped()));
                    }
                }
            }
            _ => {
                for argument in arguments {
                    children.push((*argument, variance));
                }
            }
        }
        children
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "recursive variance walk carries explicit tally state and cycle tracking"
    )]
    fn tally_alias_occurrences(
        &mut self,
        type_id: TypeId,
        variance: Variance,
        class_root: bool,
        parameters: &[SymbolId],
        masks: &mut [u8],
        visiting: &mut HashSet<(TypeId, Variance, bool)>,
        target_stack: &mut Vec<VarianceTarget>,
        saw_cycle: &mut bool,
    ) {
        if self
            .cancel
            .as_ref()
            .is_some_and(|token| token.is_cancelled())
        {
            return;
        }
        if !visiting.insert((type_id, variance, class_root)) {
            return;
        }
        let mut children: Vec<(TypeId, Variance)> = Vec::new();
        let mut preserve_class_root = false;
        let nested_target = match self.table.get(type_id) {
            Type::AppliedAlias {
                symbol: nested_symbol,
                arguments,
            } => Some((VarianceTarget::Alias(*nested_symbol), arguments.clone())),
            Type::AppliedClass {
                symbol: nested_symbol,
                arguments,
            } => Some((VarianceTarget::Class(*nested_symbol), arguments.clone())),
            _ => None,
        };
        if let Some((target, arguments)) = nested_target {
            children.extend(self.nested_target_argument_children(
                target,
                &arguments,
                variance,
                target_stack,
                saw_cycle,
            ));
        } else {
            match self.table.get(type_id) {
                Type::Named(symbol) => {
                    if let Some(index) = parameters.iter().position(|candidate| candidate == symbol)
                    {
                        masks[index] |= match variance {
                            Variance::Covariant => OCCURS_COVARIANT,
                            Variance::Contravariant => OCCURS_CONTRAVARIANT,
                        };
                    }
                }
                Type::Array(element) => children.push((*element, variance)),
                Type::Tuple(shape) => {
                    for element in shape
                        .prefix
                        .iter()
                        .chain(shape.rest.iter())
                        .chain(shape.suffix.iter())
                    {
                        children.push((*element, variance));
                    }
                }
                Type::Union(members) | Type::Intersection(members) => {
                    preserve_class_root = class_root;
                    for member in members {
                        children.push((*member, variance));
                    }
                }
                Type::ObjectType(object) => {
                    self.tally_object_children(object, variance, class_root, &mut children);
                }
                Type::Function(signature) => {
                    Self::tally_signature_children(signature, variance, false, &mut children);
                }
                Type::Record {
                    key,
                    value,
                    optional_value,
                } => {
                    children.push((*key, variance.flipped()));
                    children.push((*value, variance));
                    if let Some(optional_value) = optional_value {
                        children.push((*optional_value, variance));
                    }
                }
                Type::Keyof(inner) => children.push((*inner, variance.flipped())),
                Type::IndexedAccess { object, index } => {
                    children.push((*object, variance));
                    children.push((*index, variance));
                }
                Type::TypeQuery {
                    arguments, target, ..
                } => {
                    for argument in arguments {
                        children.push((*argument, variance));
                    }
                    children.push((*target, variance));
                }
                Type::ConstructorType {
                    arguments,
                    structural,
                    ..
                } => {
                    for argument in arguments {
                        children.push((*argument, variance));
                    }
                    children.push((*structural, variance));
                }
                Type::This { constraint, .. } => children.push((*constraint, variance)),
                _ => {}
            }
        }
        for (child, child_variance) in children {
            self.tally_alias_occurrences(
                child,
                child_variance,
                preserve_class_root,
                parameters,
                masks,
                visiting,
                target_stack,
                saw_cycle,
            );
        }
    }
}
