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

#[derive(Clone, Copy)]
struct ParamEdge {
    caller: VarianceTarget,
    argument: TypeId,
    site_variance: TallyVariance,
}

struct TargetState {
    template: TypeId,
    masks: Vec<u8>,
    parameter_indices: HashMap<SymbolId, usize>,
}

#[derive(Default)]
struct VarianceGraph {
    users: HashMap<VarianceTarget, Vec<VarianceTarget>>,
    targets: HashMap<VarianceTarget, TargetState>,
    param_edges: HashMap<(VarianceTarget, usize), Vec<ParamEdge>>,
    finished: Vec<VarianceTarget>,
    component: HashMap<VarianceTarget, usize>,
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
            for (comp_id, component) in components.iter().enumerate().rev() {
                self.solve_component(comp_id, component, &mut graph)?;
            }
            self.check_variance_cancel()?;
            self.variance_cache.extend(
                graph
                    .targets
                    .into_iter()
                    .map(|(target, state)| (target, Some(state.masks))),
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

    fn target_arity(&self, target: VarianceTarget) -> Option<usize> {
        if let Some(entry) = self.variance_cache.get(&target) {
            return entry.as_ref().map(Vec::len);
        }
        self.variance_template(target)
            .map(|(_, params)| params.len())
    }

    fn check_variance_cancel(&self) -> Option<()> {
        if let Some(token) = &self.cancel {
            token.check().ok()?;
        }
        Some(())
    }

    fn collect_template_dependencies(
        &self,
        template: TypeId,
        mut on_target: impl FnMut(VarianceTarget),
    ) -> Option<()> {
        let mut seen = HashSet::new();
        let mut stack = vec![template];
        let mut scratch = Vec::new();
        while let Some(type_id) = stack.pop() {
            self.check_variance_cancel()?;
            if !seen.insert(type_id) {
                continue;
            }
            match self.table.get(type_id) {
                Type::AppliedAlias { symbol, arguments } => {
                    on_target(VarianceTarget::Alias(*symbol));
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            self.check_variance_cancel()?;
                        }
                        stack.push(arg);
                    }
                }
                Type::AppliedClass { symbol, arguments } => {
                    on_target(VarianceTarget::Class(*symbol));
                    for (idx, &arg) in arguments.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            self.check_variance_cancel()?;
                        }
                        stack.push(arg);
                    }
                }
                Type::Named(_) => {}
                ty => {
                    scratch.clear();
                    self.tally_structural_children(ty, TallyVariance::Covariant, &mut scratch);
                    for (idx, &(child_id, _)) in scratch.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            self.check_variance_cancel()?;
                        }
                        stack.push(child_id);
                    }
                }
            }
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
            if graph.targets.contains_key(&target) {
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
            graph.targets.insert(
                target,
                TargetState {
                    template,
                    masks: vec![0; parameters.len()],
                    parameter_indices: index_map,
                },
            );
            visits.push(Visit::Finish(target));
            self.collect_template_dependencies(template, |nested| {
                visits.push(Visit::Enter(nested, Some(target)));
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

    fn solve_component(
        &mut self,
        comp_id: usize,
        component: &[VarianceTarget],
        graph: &mut VarianceGraph,
    ) -> Option<()> {
        let mut component_visited: HashMap<VarianceTarget, HashSet<(TypeId, TallyVariance)>> =
            HashMap::with_capacity(component.len());
        let mut node_queue: Vec<(VarianceTarget, TypeId, TallyVariance)> =
            Vec::with_capacity(component.len());
        let mut deferred_bivariant_nodes: Vec<(VarianceTarget, TypeId)> = Vec::new();
        let mut strict_params: Vec<(VarianceTarget, usize, u8)> = Vec::new();
        let mut bivariant_params: Vec<(VarianceTarget, usize)> = Vec::new();

        for &target in component {
            component_visited.insert(target, HashSet::new());
            let template = graph.targets[&target].template;
            node_queue.push((target, template, TallyVariance::Covariant));
            #[cfg(test)]
            {
                self.variance_template_visits += 1;
            }
        }

        // Phase 1: reach exact strict-variance fixed point across `(target, parameter)` edges.
        self.drain_variance_worklist(
            comp_id,
            false,
            graph,
            &mut component_visited,
            &mut node_queue,
            &mut deferred_bivariant_nodes,
            &mut strict_params,
            &mut bivariant_params,
        )?;

        // Phase 2: propagate `OCCURS_BIVARIANT` only from parameters with no strict bits.
        for &(caller, type_id) in &deferred_bivariant_nodes {
            node_queue.push((caller, type_id, TallyVariance::Bivariant));
        }
        deferred_bivariant_nodes.clear();
        for &target in component {
            let masks = &graph.targets[&target].masks;
            for (idx, &mask) in masks.iter().enumerate() {
                if idx & 0xFF == 0 {
                    self.check_variance_cancel()?;
                }
                if mask == OCCURS_BIVARIANT {
                    bivariant_params.push((target, idx));
                }
            }
        }
        self.drain_variance_worklist(
            comp_id,
            true,
            graph,
            &mut component_visited,
            &mut node_queue,
            &mut deferred_bivariant_nodes,
            &mut strict_params,
            &mut bivariant_params,
        )?;

        // Phase 3: default still-unobserved parameters in this SCC to covariant and propagate.
        let mut defaulted = false;
        for &target in component {
            let masks = &mut graph
                .targets
                .get_mut(&target)
                .expect("component target")
                .masks;
            for (idx, mask) in masks.iter_mut().enumerate() {
                if idx & 0xFF == 0 {
                    self.check_variance_cancel()?;
                }
                if *mask == 0 {
                    *mask = OCCURS_COVARIANT;
                    strict_params.push((target, idx, OCCURS_COVARIANT));
                    defaulted = true;
                }
            }
        }
        if defaulted {
            self.drain_variance_worklist(
                comp_id,
                false,
                graph,
                &mut component_visited,
                &mut node_queue,
                &mut deferred_bivariant_nodes,
                &mut strict_params,
                &mut bivariant_params,
            )?;
            for &(caller, type_id) in &deferred_bivariant_nodes {
                node_queue.push((caller, type_id, TallyVariance::Bivariant));
            }
            deferred_bivariant_nodes.clear();
            self.drain_variance_worklist(
                comp_id,
                true,
                graph,
                &mut component_visited,
                &mut node_queue,
                &mut deferred_bivariant_nodes,
                &mut strict_params,
                &mut bivariant_params,
            )?;
        }

        for &target in component {
            let param_len = graph.targets[&target].masks.len();
            for idx in 0..param_len {
                graph.param_edges.remove(&(target, idx));
            }
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_variance_worklist(
        &self,
        comp_id: usize,
        in_bivariant_phase: bool,
        graph: &mut VarianceGraph,
        component_visited: &mut HashMap<VarianceTarget, HashSet<(TypeId, TallyVariance)>>,
        node_queue: &mut Vec<(VarianceTarget, TypeId, TallyVariance)>,
        deferred_bivariant_nodes: &mut Vec<(VarianceTarget, TypeId)>,
        strict_params: &mut Vec<(VarianceTarget, usize, u8)>,
        bivariant_params: &mut Vec<(VarianceTarget, usize)>,
    ) -> Option<()> {
        let mut local_children: Vec<(TypeId, TallyVariance)> = Vec::new();
        loop {
            while let Some((caller, type_id, variance)) = node_queue.pop() {
                self.check_variance_cancel()?;
                let already_visited = !component_visited
                    .get_mut(&caller)
                    .expect("component target")
                    .insert((type_id, variance));
                if already_visited {
                    continue;
                }

                match self.table.get(type_id) {
                    Type::Named(symbol) => {
                        let state = graph.targets.get_mut(&caller).expect("component target");
                        let Some(&idx) = state.parameter_indices.get(symbol) else {
                            continue;
                        };
                        let bit = match variance {
                            TallyVariance::Covariant => OCCURS_COVARIANT,
                            TallyVariance::Contravariant => OCCURS_CONTRAVARIANT,
                            TallyVariance::Bivariant => OCCURS_BIVARIANT,
                        };
                        let prev = state.masks[idx];
                        if prev & bit != 0 {
                            continue;
                        }
                        state.masks[idx] = prev | bit;
                        if bit != OCCURS_BIVARIANT {
                            strict_params.push((caller, idx, bit));
                        } else if in_bivariant_phase
                            && (state.masks[idx] & (OCCURS_COVARIANT | OCCURS_CONTRAVARIANT)) == 0
                        {
                            bivariant_params.push((caller, idx));
                        }
                    }
                    Type::AppliedAlias { symbol, arguments } => {
                        self.enqueue_applied_target(
                            comp_id,
                            in_bivariant_phase,
                            caller,
                            VarianceTarget::Alias(*symbol),
                            arguments,
                            variance,
                            graph,
                            node_queue,
                            deferred_bivariant_nodes,
                        )?;
                    }
                    Type::AppliedClass { symbol, arguments } => {
                        self.enqueue_applied_target(
                            comp_id,
                            in_bivariant_phase,
                            caller,
                            VarianceTarget::Class(*symbol),
                            arguments,
                            variance,
                            graph,
                            node_queue,
                            deferred_bivariant_nodes,
                        )?;
                    }
                    ty => {
                        local_children.clear();
                        self.tally_structural_children(ty, variance, &mut local_children);
                        for (idx, &(child_id, child_var)) in local_children.iter().enumerate() {
                            if idx & 0xFF == 0 {
                                self.check_variance_cancel()?;
                            }
                            node_queue.push((caller, child_id, child_var));
                        }
                    }
                }
            }

            if !in_bivariant_phase {
                let Some((callee, param_idx, delta_strict)) = strict_params.pop() else {
                    break;
                };
                self.check_variance_cancel()?;
                if let Some(edges) = graph.param_edges.get(&(callee, param_idx)) {
                    for (idx, edge) in edges.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            self.check_variance_cancel()?;
                        }
                        if edge.site_variance == TallyVariance::Bivariant {
                            node_queue.push((edge.caller, edge.argument, TallyVariance::Bivariant));
                        } else {
                            if delta_strict & OCCURS_COVARIANT != 0 {
                                node_queue.push((edge.caller, edge.argument, edge.site_variance));
                            }
                            if delta_strict & OCCURS_CONTRAVARIANT != 0 {
                                node_queue.push((
                                    edge.caller,
                                    edge.argument,
                                    edge.site_variance.flipped(),
                                ));
                            }
                        }
                    }
                }
            } else {
                let Some((callee, param_idx)) = bivariant_params.pop() else {
                    break;
                };
                self.check_variance_cancel()?;
                if let Some(edges) = graph.param_edges.get(&(callee, param_idx)) {
                    for (idx, edge) in edges.iter().enumerate() {
                        if idx & 0xFF == 0 {
                            self.check_variance_cancel()?;
                        }
                        node_queue.push((edge.caller, edge.argument, TallyVariance::Bivariant));
                    }
                }
            }
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    fn enqueue_applied_target(
        &self,
        comp_id: usize,
        in_bivariant_phase: bool,
        caller: VarianceTarget,
        callee: VarianceTarget,
        arguments: &[TypeId],
        variance: TallyVariance,
        graph: &mut VarianceGraph,
        node_queue: &mut Vec<(VarianceTarget, TypeId, TallyVariance)>,
        deferred_bivariant_nodes: &mut Vec<(VarianceTarget, TypeId)>,
    ) -> Option<()> {
        if self.target_arity(callee) != Some(arguments.len()) {
            for (idx, &arg) in arguments.iter().enumerate() {
                if idx & 0xFF == 0 {
                    self.check_variance_cancel()?;
                }
                node_queue.push((caller, arg, variance));
            }
            return Some(());
        }

        let same_component = graph.component.get(&callee) == Some(&comp_id);
        if !same_component {
            let external_masks = if let Some(state) = graph.targets.get(&callee) {
                state.masks.as_slice()
            } else {
                self.variance_cache[&callee]
                    .as_deref()
                    .expect("matching external target arity")
            };
            for (idx, (&argument, &mask)) in arguments.iter().zip(external_masks).enumerate() {
                if idx & 0xFF == 0 {
                    self.check_variance_cancel()?;
                }
                if mask == 0 {
                    continue;
                }
                let strict = mask & (OCCURS_COVARIANT | OCCURS_CONTRAVARIANT);
                if variance == TallyVariance::Bivariant || strict == 0 {
                    if in_bivariant_phase || variance == TallyVariance::Bivariant {
                        node_queue.push((caller, argument, TallyVariance::Bivariant));
                    } else {
                        deferred_bivariant_nodes.push((caller, argument));
                    }
                    continue;
                }
                if strict & OCCURS_COVARIANT != 0 {
                    node_queue.push((caller, argument, variance));
                }
                if strict & OCCURS_CONTRAVARIANT != 0 {
                    node_queue.push((caller, argument, variance.flipped()));
                }
            }
            return Some(());
        }

        for (param_idx, &argument) in arguments.iter().enumerate() {
            if param_idx & 0xFF == 0 {
                self.check_variance_cancel()?;
            }
            graph
                .param_edges
                .entry((callee, param_idx))
                .or_default()
                .push(ParamEdge {
                    caller,
                    argument,
                    site_variance: variance,
                });
            let mask = graph.targets[&callee].masks[param_idx];
            if mask == 0 {
                continue;
            }
            let strict = mask & (OCCURS_COVARIANT | OCCURS_CONTRAVARIANT);
            if variance == TallyVariance::Bivariant {
                node_queue.push((caller, argument, TallyVariance::Bivariant));
            } else if strict != 0 {
                if strict & OCCURS_COVARIANT != 0 {
                    node_queue.push((caller, argument, variance));
                }
                if strict & OCCURS_CONTRAVARIANT != 0 {
                    node_queue.push((caller, argument, variance.flipped()));
                }
            } else if in_bivariant_phase && (mask & OCCURS_BIVARIANT != 0) {
                node_queue.push((caller, argument, TallyVariance::Bivariant));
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
            Type::ObjectType(object) if is_pure_callable_object(object) => {
                for signature in &object.call_signatures {
                    Self::tally_signature_children(signature, variance, true, children);
                }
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

fn is_pure_callable_object(object: &ObjectType) -> bool {
    !object.call_signatures.is_empty()
        && object.properties.is_empty()
        && object.construct_signatures.is_empty()
        && object.index_signatures.is_empty()
        && object.generator_return.is_none()
        && object.iterator_property.is_none()
        && object.async_iterator_property.is_none()
}
