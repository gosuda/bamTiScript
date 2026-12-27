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
    /// position. Completed context-independent tallies (no back-edge to an
    /// open ancestor on `target_stack`) are memoized per inference session so
    /// diamond type graphs run in linear time.
    pub(super) fn alias_parameter_variances(
        &mut self,
        symbol: SymbolId,
        target_stack: &mut Vec<VarianceTarget>,
    ) -> (Option<Vec<u8>>, usize) {
        if let Some(cached) = self.alias_variance_cache.get(&symbol) {
            return (cached.clone(), usize::MAX);
        }
        let parameters = self.table.alias_type_parameters(symbol).to_vec();
        if parameters.is_empty() {
            self.alias_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        }
        let Some(template) = self.table.alias_variance_template_raw(symbol) else {
            self.alias_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        };
        if matches!(self.table.get(template), Type::Error) {
            self.alias_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        }

        let my_depth = target_stack.len();
        let mut masks = vec![0_u8; parameters.len()];
        let mut visiting = HashSet::new();
        let mut min_cycle_depth = usize::MAX;
        target_stack.push(VarianceTarget::Alias(symbol));
        self.tally_alias_occurrences(
            template,
            Variance::Covariant,
            &parameters,
            &mut masks,
            &mut visiting,
            target_stack,
            &mut min_cycle_depth,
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
        if !cancelled && min_cycle_depth >= my_depth {
            self.alias_variance_cache
                .insert(symbol, Some(masks.clone()));
        }
        (Some(masks), min_cycle_depth)
    }

    pub(super) fn class_parameter_variances(
        &mut self,
        symbol: SymbolId,
        target_stack: &mut Vec<VarianceTarget>,
    ) -> (Option<Vec<u8>>, usize) {
        if let Some(cached) = self.class_variance_cache.get(&symbol) {
            return (cached.clone(), usize::MAX);
        }
        let parameters = self.table.class_type_parameters(symbol).to_vec();
        if parameters.is_empty() {
            self.class_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        }
        let Some(template) = self.table.class_template_raw(symbol) else {
            self.class_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        };
        if matches!(self.table.get(template), Type::Error) {
            self.class_variance_cache.insert(symbol, None);
            return (None, usize::MAX);
        }

        let my_depth = target_stack.len();
        let mut masks = vec![0_u8; parameters.len()];
        let mut visiting = HashSet::new();
        let mut min_cycle_depth = usize::MAX;
        target_stack.push(VarianceTarget::Class(symbol));
        self.tally_alias_occurrences(
            template,
            Variance::Covariant,
            &parameters,
            &mut masks,
            &mut visiting,
            target_stack,
            &mut min_cycle_depth,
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
        if !cancelled && min_cycle_depth >= my_depth {
            self.class_variance_cache
                .insert(symbol, Some(masks.clone()));
        }
        (Some(masks), min_cycle_depth)
    }

    fn tally_signature_children(
        signature: &FunctionSignature,
        variance: Variance,
        children: &mut Vec<(TypeId, Variance)>,
    ) {
        for parameter in signature.parameters() {
            children.push((parameter.type_id(), variance.flipped()));
        }
        children.push((signature.return_type(), variance));
    }

    fn tally_object_children(
        object: &ObjectType,
        variance: Variance,
        children: &mut Vec<(TypeId, Variance)>,
    ) {
        for property in &object.properties {
            children.push((property.type_id(), variance));
        }
        for signature in &object.call_signatures {
            Self::tally_signature_children(signature, variance, children);
        }
        for entry in &object.construct_signatures {
            Self::tally_signature_children(&entry.signature, variance, children);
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
            children.push((iterator.type_id(), variance));
        }
        if let Some(iterator) = &object.async_iterator_property {
            children.push((iterator.type_id(), variance));
        }
    }

    fn nested_target_argument_children(
        &mut self,
        target: VarianceTarget,
        arguments: &[TypeId],
        variance: Variance,
        target_stack: &mut Vec<VarianceTarget>,
        min_cycle_depth: &mut usize,
    ) -> Vec<(TypeId, Variance)> {
        let mut children = Vec::new();
        let nested_masks = if let Some(cycle_depth) = target_stack
            .iter()
            .position(|candidate| *candidate == target)
        {
            *min_cycle_depth = (*min_cycle_depth).min(cycle_depth);
            None
        } else {
            let (masks, nested_cycle_depth) = match target {
                VarianceTarget::Alias(symbol) => {
                    self.alias_parameter_variances(symbol, target_stack)
                }
                VarianceTarget::Class(symbol) => {
                    self.class_parameter_variances(symbol, target_stack)
                }
            };
            *min_cycle_depth = (*min_cycle_depth).min(nested_cycle_depth);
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
        reason = "recursive variance walk carries explicit tally state and cycle depth"
    )]
    fn tally_alias_occurrences(
        &mut self,
        type_id: TypeId,
        variance: Variance,
        parameters: &[SymbolId],
        masks: &mut [u8],
        visiting: &mut HashSet<(TypeId, Variance)>,
        target_stack: &mut Vec<VarianceTarget>,
        min_cycle_depth: &mut usize,
    ) {
        if self
            .cancel
            .as_ref()
            .is_some_and(|token| token.is_cancelled())
        {
            return;
        }
        if !visiting.insert((type_id, variance)) {
            return;
        }
        let mut children: Vec<(TypeId, Variance)> = Vec::new();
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
                min_cycle_depth,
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
                    for member in members {
                        children.push((*member, variance));
                    }
                }
                Type::ObjectType(object) => {
                    Self::tally_object_children(object, variance, &mut children);
                }
                Type::Function(signature) => {
                    Self::tally_signature_children(signature, variance, &mut children);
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
                parameters,
                masks,
                visiting,
                target_stack,
                min_cycle_depth,
            );
        }
    }
}
