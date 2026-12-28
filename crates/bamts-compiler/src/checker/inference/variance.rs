use std::collections::{HashMap, HashSet};

use super::{
    CandidateFreshness, FunctionSignature, InferenceContext, OCCURS_BIVARIANT,
    OCCURS_CONTRAVARIANT, OCCURS_COVARIANT, ObjectType, SymbolId, Type, TypeId, Variance,
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum VarianceTarget {
    Alias(SymbolId),
    Class(SymbolId),
}

enum Visit {
    Enter(VarianceTarget, Option<VarianceTarget>),
    Finish(VarianceTarget),
}

#[derive(Default)]
struct VarianceGraph {
    users: HashMap<VarianceTarget, Vec<VarianceTarget>>,
    masks: HashMap<VarianceTarget, Vec<u8>>,
    parameter_indices: HashMap<VarianceTarget, HashMap<SymbolId, usize>>,
    finished: Vec<VarianceTarget>,
    component: HashMap<VarianceTarget, usize>,
}

impl VarianceGraph {
    fn merge_evidence(&mut self, target: VarianceTarget, evidence: Vec<u8>) -> bool {
        let masks = self
            .masks
            .get_mut(&target)
            .expect("discovered variance target");
        let mut changed = false;
        for (mask, incoming) in masks.iter_mut().zip(evidence) {
            let merged = *mask | incoming;
            changed |= merged != *mask;
            *mask = merged;
        }
        changed
    }

    fn default_unobserved(&mut self, component: &[VarianceTarget]) -> bool {
        let mut defaulted = false;
        for target in component {
            let masks = self
                .masks
                .get_mut(target)
                .expect("discovered variance target");
            for mask in masks.iter_mut().filter(|mask| **mask == 0) {
                *mask = OCCURS_COVARIANT;
                defaulted = true;
            }
        }
        defaulted
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum TallyVariance {
    Covariant,
    Contravariant,
    Bivariant,
}

impl TallyVariance {
    fn flipped(self) -> Self {
        match self {
            Self::Covariant => Self::Contravariant,
            Self::Contravariant => Self::Covariant,
            Self::Bivariant => Self::Bivariant,
        }
    }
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
        let Some(masks) = self.alias_parameter_variances(parameter_symbol) else {
            return false;
        };
        for ((parameter_argument, argument_argument), mask) in parameter_arguments
            .iter()
            .zip(&argument_arguments)
            .zip(masks.iter())
        {
            let strict = mask & (OCCURS_COVARIANT | OCCURS_CONTRAVARIANT);
            if strict != 0 {
                if strict & OCCURS_COVARIANT != 0 {
                    self.infer_types(
                        *parameter_argument,
                        *argument_argument,
                        false,
                        variance,
                        freshness,
                        source,
                    );
                }
                if strict & OCCURS_CONTRAVARIANT != 0 {
                    self.infer_types(
                        *parameter_argument,
                        *argument_argument,
                        false,
                        variance.flipped(),
                        freshness,
                        source,
                    );
                }
            } else if mask & OCCURS_BIVARIANT != 0 {
                self.infer_types(
                    *parameter_argument,
                    *argument_argument,
                    false,
                    variance.method_input(parameter_type, argument_type),
                    freshness,
                    source,
                );
            }
        }
        true
    }

    pub(super) fn alias_parameter_variances(&mut self, symbol: SymbolId) -> Option<Vec<u8>> {
        let root = VarianceTarget::Alias(symbol);
        if !self.variance_cache.contains_key(&root) {
            let mut graph = self.discover_variances(root)?;
            let components = self.variance_components(&mut graph)?;
            for component in components.iter().rev() {
                self.propagate_variances(component, &mut graph)?;
                if graph.default_unobserved(component) {
                    self.propagate_variances(component, &mut graph)?;
                }
            }
            self.check_variance_cancel()?;
            self.variance_cache.extend(
                graph
                    .masks
                    .into_iter()
                    .map(|(target, masks)| (target, Some(masks))),
            );
        }
        self.variance_cache[&root].clone()
    }

    fn variance_template(&self, target: VarianceTarget) -> Option<(TypeId, &[SymbolId])> {
        let (template, parameters) = match target {
            VarianceTarget::Alias(symbol) => (
                self.table.alias_variance_template_raw(symbol)?,
                self.table.alias_type_parameters(symbol),
            ),
            VarianceTarget::Class(symbol) => (
                self.table.class_template_raw(symbol)?,
                self.table.class_type_parameters(symbol),
            ),
        };
        (!parameters.is_empty() && !matches!(self.table.get(template), Type::Error))
            .then_some((template, parameters))
    }

    fn check_variance_cancel(&self) -> Option<()> {
        if let Some(token) = &self.cancel {
            token.check().ok()?;
        }
        Some(())
    }

    fn discover_variances(&mut self, root: VarianceTarget) -> Option<VarianceGraph> {
        let mut graph = VarianceGraph::default();
        let mut visits = vec![Visit::Enter(root, None)];
        while let Some(visit) = visits.pop() {
            self.check_variance_cancel()?;
            let (target, user) = match visit {
                Visit::Finish(target) => {
                    graph.finished.push(target);
                    continue;
                }
                Visit::Enter(target, user) => (target, user),
            };
            if self.variance_cache.contains_key(&target) {
                continue;
            }
            if let Some(user) = user {
                graph.users.entry(target).or_default().push(user);
            }
            if graph.masks.contains_key(&target) {
                continue;
            }
            let Some((template, parameters)) = self.variance_template(target) else {
                self.variance_cache.insert(target, None);
                continue;
            };
            let mut index_map = HashMap::with_capacity(parameters.len());
            for (index, &parameter) in parameters.iter().enumerate() {
                if index & 0xFF == 0 {
                    self.check_variance_cancel()?;
                }
                index_map.insert(parameter, index);
            }
            graph.masks.insert(target, vec![0; parameters.len()]);
            graph.parameter_indices.insert(target, index_map);
            visits.push(Visit::Finish(target));
            self.walk_variance_template(template, 0, None, |nested| {
                visits.push(Visit::Enter(nested, Some(target)));
                None
            })?;
            #[cfg(test)]
            {
                self.variance_template_visits += 1;
            }
        }
        Some(graph)
    }

    fn variance_components(&self, graph: &mut VarianceGraph) -> Option<Vec<Vec<VarianceTarget>>> {
        let mut components = Vec::new();
        while let Some(start) = graph.finished.pop() {
            if graph.component.contains_key(&start) {
                continue;
            }
            let mut members = Vec::new();
            let mut pending = vec![start];
            while let Some(target) = pending.pop() {
                self.check_variance_cancel()?;
                if graph.component.contains_key(&target) {
                    continue;
                }
                graph.component.insert(target, components.len());
                members.push(target);
                if let Some(users) = graph.users.get(&target) {
                    pending.extend_from_slice(users);
                }
            }
            components.push(members);
        }
        Some(components)
    }

    fn propagate_variances(
        &mut self,
        component: &[VarianceTarget],
        graph: &mut VarianceGraph,
    ) -> Option<()> {
        let mut pending = component.to_vec();
        let mut queued: HashSet<_> = component.iter().copied().collect();
        while let Some(target) = pending.pop() {
            queued.remove(&target);
            self.check_variance_cancel()?;
            #[cfg(test)]
            {
                self.variance_template_visits += 1;
            }
            let (template, parameters) = self.variance_template(target)?;
            let parameter_indices = graph.parameter_indices.get(&target);
            let evidence = self.walk_variance_template(
                template,
                parameters.len(),
                parameter_indices,
                |nested| {
                    if let Some(masks) = graph.masks.get(&nested) {
                        Some(masks.as_slice())
                    } else {
                        self.variance_cache[&nested].as_deref()
                    }
                },
            )?;
            if !graph.merge_evidence(target, evidence) {
                continue;
            }
            let Some(users) = graph.users.get(&target) else {
                continue;
            };
            for &user in users {
                if graph.component[&user] == graph.component[&target] && queued.insert(user) {
                    pending.push(user);
                }
            }
        }
        Some(())
    }

    fn tally_signature_children(
        signature: &FunctionSignature,
        variance: TallyVariance,
        bivariant_parameters: bool,
        children: &mut Vec<(TypeId, TallyVariance)>,
    ) {
        let parameter_variance = if bivariant_parameters {
            TallyVariance::Bivariant
        } else {
            variance.flipped()
        };
        for parameter in signature.parameters() {
            children.push((parameter.type_id(), parameter_variance));
        }
        children.push((signature.return_type(), variance));
    }

    fn tally_method_member_children(
        &self,
        type_id: TypeId,
        variance: TallyVariance,
        children: &mut Vec<(TypeId, TallyVariance)>,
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
        variance: TallyVariance,
        children: &mut Vec<(TypeId, TallyVariance)>,
    ) {
        for property in &object.properties {
            if property.is_method() {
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
            if iterator.is_method() {
                self.tally_method_member_children(iterator.type_id(), variance, children);
            } else {
                children.push((iterator.type_id(), variance));
            }
        }
        if let Some(iterator) = &object.async_iterator_property {
            if iterator.is_method() {
                self.tally_method_member_children(iterator.type_id(), variance, children);
            } else {
                children.push((iterator.type_id(), variance));
            }
        }
    }

    fn nested_target_argument_children(
        nested_masks: Option<&[u8]>,
        arguments: &[TypeId],
        variance: TallyVariance,
        children: &mut Vec<(TypeId, TallyVariance)>,
    ) {
        let Some(masks) = nested_masks.filter(|masks| masks.len() == arguments.len()) else {
            children.extend(arguments.iter().map(|&argument| (argument, variance)));
            return;
        };
        for (&argument, &mask) in arguments.iter().zip(masks) {
            if mask == 0 {
                continue;
            }
            let strict = mask & (OCCURS_COVARIANT | OCCURS_CONTRAVARIANT);
            if variance == TallyVariance::Bivariant || strict == 0 {
                children.push((argument, TallyVariance::Bivariant));
                continue;
            }
            if strict & OCCURS_COVARIANT != 0 {
                children.push((argument, variance));
            }
            if strict & OCCURS_CONTRAVARIANT != 0 {
                children.push((argument, variance.flipped()));
            }
        }
    }

    fn walk_variance_template<'m>(
        &self,
        template: TypeId,
        parameter_count: usize,
        parameter_indices: Option<&HashMap<SymbolId, usize>>,
        mut nested_masks: impl FnMut(VarianceTarget) -> Option<&'m [u8]>,
    ) -> Option<Vec<u8>> {
        let mut masks = vec![0; parameter_count];
        let mut visited = HashSet::new();
        let mut children = vec![(template, TallyVariance::Covariant)];
        while let Some((type_id, variance)) = children.pop() {
            self.check_variance_cancel()?;
            if !visited.insert((type_id, variance)) {
                continue;
            }
            match self.table.get(type_id) {
                Type::AppliedAlias { symbol, arguments } => Self::nested_target_argument_children(
                    nested_masks(VarianceTarget::Alias(*symbol)),
                    arguments,
                    variance,
                    &mut children,
                ),
                Type::AppliedClass { symbol, arguments } => Self::nested_target_argument_children(
                    nested_masks(VarianceTarget::Class(*symbol)),
                    arguments,
                    variance,
                    &mut children,
                ),
                Type::Named(symbol) => {
                    let Some(&index) = parameter_indices.and_then(|map| map.get(symbol)) else {
                        continue;
                    };
                    masks[index] |= match variance {
                        TallyVariance::Covariant => OCCURS_COVARIANT,
                        TallyVariance::Contravariant => OCCURS_CONTRAVARIANT,
                        TallyVariance::Bivariant => OCCURS_BIVARIANT,
                    };
                }
                ty => self.tally_structural_children(ty, variance, &mut children),
            }
        }
        Some(masks)
    }

    fn tally_structural_children(
        &self,
        ty: &Type,
        variance: TallyVariance,
        children: &mut Vec<(TypeId, TallyVariance)>,
    ) {
        match ty {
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
                children.extend(members.iter().map(|&member| (member, variance)));
            }
            Type::ObjectType(object) => self.tally_object_children(object, variance, children),
            Type::Function(signature) => {
                Self::tally_signature_children(signature, variance, false, children);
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
            }
            | Type::ConstructorType {
                arguments,
                structural: target,
                ..
            } => {
                children.extend(arguments.iter().map(|&argument| (argument, variance)));
                children.push((*target, variance));
            }
            Type::This { constraint, .. } => children.push((*constraint, variance)),
            _ => {}
        }
    }
}
