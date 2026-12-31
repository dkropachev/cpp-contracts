//! CFG basic-block builder and SSA versioning / phi-node construction engine
//! guaranteeing globally unique `SsaVar` definitions and valid predecessor edges.

use contracts_ir::{
    BasicBlock, BlockId, CfgStmt, CfgTerminator, LoopHeader, PhiIncoming, PhiNode, SharedExpr,
    SharedType, SourceSpan, SsaVar,
};
use std::collections::{BTreeMap, BTreeSet};

/// Snapshot of live local/parameter variable bindings at a CFG program point.
/// Maps source variable name -> `(current SSA expression, variable type)`.
pub type SsaState = BTreeMap<String, (SharedExpr, SharedType)>;

/// Stateful CFG/SSA builder for a single C++ function.
pub struct CfgBuilder {
    pub blocks: Vec<BasicBlock>,
    terminated: Vec<bool>,
    pub current: BlockId,
    next_version: BTreeMap<String, u32>,
    pub ssa: SsaState,
}

impl CfgBuilder {
    pub fn new() -> Self {
        let mut builder = Self {
            blocks: Vec::new(),
            terminated: Vec::new(),
            current: BlockId(0),
            next_version: BTreeMap::new(),
            ssa: SsaState::new(),
        };
        let entry = builder.new_block();
        builder.current = entry;
        builder
    }

    /// Allocate a fresh empty basic block and return its `BlockId`.
    pub fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            loop_header: None,
            phis: Vec::new(),
            statements: Vec::new(),
            terminator: CfgTerminator::Unreachable { span: None },
        });
        self.terminated.push(false);
        id
    }

    /// Switch emission cursor to `id`.
    pub fn switch_to(&mut self, id: BlockId) {
        self.current = id;
    }

    /// Return `true` if the current basic block already has a terminator.
    pub fn is_terminated(&self) -> bool {
        self.terminated
            .get(self.current.0 as usize)
            .copied()
            .unwrap_or(true)
    }

    /// Allocate a globally unique [`SsaVar`] for `base_name` in this function.
    pub fn fresh_ssa(&mut self, base_name: &str, ty: SharedType) -> SsaVar {
        let clean = sanitize_ssa_base(base_name);
        let ver = self.next_version.entry(clean.clone()).or_insert(0);
        let assigned = *ver;
        *ver += 1;
        SsaVar::new(clean, assigned, ty)
    }

    /// Bind a source variable name to a value and type in the current SSA state.
    pub fn bind_var(&mut self, name: impl Into<String>, value: SharedExpr, ty: SharedType) {
        self.ssa.insert(name.into(), (value, ty));
    }

    /// Read the current SSA expression and type for `name`.
    pub fn read_var(&self, name: &str) -> Option<(SharedExpr, SharedType)> {
        self.ssa.get(name).cloned()
    }

    /// Append a statement to the current basic block and return its statement index.
    pub fn push_stmt(&mut self, stmt: CfgStmt) -> usize {
        let bb = &mut self.blocks[self.current.0 as usize];
        let idx = bb.statements.len();
        bb.statements.push(stmt);
        idx
    }

    /// Set the terminator of the current basic block (no-op if already terminated).
    pub fn terminate(&mut self, terminator: CfgTerminator) {
        let idx = self.current.0 as usize;
        if !self.terminated[idx] {
            self.blocks[idx].terminator = terminator;
            self.terminated[idx] = true;
        }
    }

    /// Set the terminator of a specific block `id`.
    pub fn terminate_block(&mut self, id: BlockId, terminator: CfgTerminator) {
        let idx = id.0 as usize;
        if !self.terminated[idx] {
            self.blocks[idx].terminator = terminator;
            self.terminated[idx] = true;
        }
    }

    /// Emit `CfgStmt::Assign` for `var_name = value`, updating the current SSA binding.
    pub fn assign_var(
        &mut self,
        var_name: &str,
        value: SharedExpr,
        ty: SharedType,
        span: Option<SourceSpan>,
    ) -> SsaVar {
        let ssa_var = self.fresh_ssa(var_name, ty.clone());
        self.push_stmt(CfgStmt::Assign {
            target: ssa_var.clone(),
            value: Box::new(value),
            span,
        });
        let ssa_ref = SharedExpr::Parameter {
            name: ssa_var.ssa_name(),
            ty: ty.clone(),
        };
        self.bind_var(var_name, ssa_ref, ty);
        ssa_var
    }

    /// Check whether `pred` actually has `target` in its outgoing CFG successors.
    pub fn has_edge(&self, pred: BlockId, target: BlockId) -> bool {
        self.blocks
            .get(pred.0 as usize)
            .is_some_and(|bb| bb.successors().contains(&target))
    }

    /// Merge incoming `(predecessor, SsaState)` pairs at `target`, emitting `PhiNode`s
    /// for all variables whose SSA values differ across reachable predecessors.
    ///
    /// Returns `true` if at least one valid predecessor reaches `target`.
    pub fn merge_predecessors(
        &mut self,
        target: BlockId,
        raw_incoming: &[(BlockId, SsaState)],
    ) -> bool {
        // Deduplicate by predecessor BlockId and keep only real CFG edges to `target`.
        let mut dedup: Vec<(BlockId, &SsaState)> = Vec::new();
        let mut seen = BTreeSet::new();
        for (pred, state) in raw_incoming {
            if self.has_edge(*pred, target) && seen.insert(*pred) {
                dedup.push((*pred, state));
            }
        }
        if dedup.is_empty() {
            return false;
        }
        if dedup.len() == 1 {
            self.ssa = dedup[0].1.clone();
            return true;
        }

        // Compute variables defined across all incoming predecessors.
        let mut common_vars: BTreeSet<String> = dedup[0].1.keys().cloned().collect();
        for (_, st) in &dedup[1..] {
            common_vars.retain(|k| st.contains_key(k));
        }

        let mut merged_ssa = SsaState::new();
        let mut phis = Vec::new();
        for var in common_vars {
            let (first_val, first_ty) = &dedup[0].1[&var];
            let all_same = dedup[1..].iter().all(|(_, st)| &st[&var].0 == first_val);
            if all_same {
                merged_ssa.insert(var, (first_val.clone(), first_ty.clone()));
            } else {
                let phi_target = self.fresh_ssa(&var, first_ty.clone());
                let incoming = dedup
                    .iter()
                    .map(|(pred, st)| PhiIncoming {
                        predecessor: *pred,
                        value: st[&var].0.clone(),
                    })
                    .collect();
                let phi_ref = SharedExpr::Parameter {
                    name: phi_target.ssa_name(),
                    ty: first_ty.clone(),
                };
                phis.push(PhiNode {
                    target: phi_target,
                    incoming,
                });
                merged_ssa.insert(var, (phi_ref, first_ty.clone()));
            }
        }

        self.blocks[target.0 as usize].phis.extend(phis);
        self.ssa = merged_ssa;
        true
    }

    /// Install a result-value `PhiNode` at `target` (for ternary `?:` or short-circuit `&&`/`||`),
    /// returning the merged expression (or the single predecessor's expression if only 1 edge arrives).
    pub fn merge_value_phi(
        &mut self,
        target: BlockId,
        base_name: &str,
        ty: SharedType,
        raw_values: &[(BlockId, SharedExpr)],
    ) -> Option<SharedExpr> {
        let mut dedup: Vec<(BlockId, SharedExpr)> = Vec::new();
        let mut seen = BTreeSet::new();
        for (pred, val) in raw_values {
            if self.has_edge(*pred, target) && seen.insert(*pred) {
                dedup.push((*pred, val.clone()));
            }
        }
        if dedup.is_empty() {
            return None;
        }
        if dedup.len() == 1 {
            return Some(dedup.remove(0).1);
        }
        let first = &dedup[0].1;
        if dedup[1..].iter().all(|(_, v)| v == first) {
            return Some(first.clone());
        }
        let phi_target = self.fresh_ssa(base_name, ty.clone());
        let incoming = dedup
            .into_iter()
            .map(|(predecessor, value)| PhiIncoming { predecessor, value })
            .collect();
        let phi_ref = SharedExpr::Parameter {
            name: phi_target.ssa_name(),
            ty,
        };
        self.blocks[target.0 as usize].phis.push(PhiNode {
            target: phi_target,
            incoming,
        });
        Some(phi_ref)
    }

    /// Pre-allocate loop-header `PhiNode`s for every live variable in `modified_vars`,
    /// seeded with the loop pre-header incoming edge `(pre_bb, pre_val)`.
    ///
    /// Returns `(var_name, phi_index)` pairs to be patched once all loop back-edges are lowered.
    pub fn install_loop_header_phis(
        &mut self,
        header: BlockId,
        pre_bb: BlockId,
        pre_ssa: &SsaState,
        modified_vars: &BTreeSet<String>,
    ) -> Vec<(String, usize)> {
        let mut bindings = Vec::new();
        for var in modified_vars {
            let Some((pre_val, ty)) = pre_ssa.get(var) else {
                continue;
            };
            let phi_target = self.fresh_ssa(var, ty.clone());
            let phi_ref = SharedExpr::Parameter {
                name: phi_target.ssa_name(),
                ty: ty.clone(),
            };
            let phi_idx = self.blocks[header.0 as usize].phis.len();
            self.blocks[header.0 as usize].phis.push(PhiNode {
                target: phi_target,
                incoming: vec![PhiIncoming {
                    predecessor: pre_bb,
                    value: pre_val.clone(),
                }],
            });
            self.ssa.insert(var.clone(), (phi_ref, ty.clone()));
            bindings.push((var.clone(), phi_idx));
        }
        bindings
    }

    /// Patch loop back-edge incoming values into pre-allocated header phis and
    /// attach the validated [`LoopHeader`] metadata to `header`.
    pub fn finalize_loop_header(
        &mut self,
        header: BlockId,
        phi_vars: &[(String, usize)],
        raw_back_edges: &[(BlockId, SsaState)],
        body_blocks: Vec<BlockId>,
        invariants: Vec<SharedExpr>,
        decreases: Option<SharedExpr>,
    ) {
        // Filter to real edges into `header` and deduplicate by predecessor BlockId.
        let mut valid_back_edges: Vec<(BlockId, &SsaState)> = Vec::new();
        let mut seen = BTreeSet::new();
        for (pred, st) in raw_back_edges {
            if self.has_edge(*pred, header) && seen.insert(*pred) {
                valid_back_edges.push((*pred, st));
            }
        }

        let bb = &mut self.blocks[header.0 as usize];
        for (var_name, phi_idx) in phi_vars {
            let phi = &mut bb.phis[*phi_idx];
            let existing_preds: BTreeSet<BlockId> =
                phi.incoming.iter().map(|i| i.predecessor).collect();
            let fallback = SharedExpr::Parameter {
                name: phi.target.ssa_name(),
                ty: phi.target.ty.clone(),
            };
            for (pred, st) in &valid_back_edges {
                if existing_preds.contains(pred) {
                    continue;
                }
                let val = st
                    .get(var_name)
                    .map(|(v, _)| v.clone())
                    .unwrap_or_else(|| fallback.clone());
                phi.incoming.push(PhiIncoming {
                    predecessor: *pred,
                    value: val,
                });
            }
        }

        let back_edge_ids: Vec<BlockId> = valid_back_edges.iter().map(|(id, _)| *id).collect();
        bb.loop_header = Some(LoopHeader {
            invariants,
            decreases,
            body_blocks,
            back_edges: back_edge_ids,
        });
    }

    /// Finish building the basic blocks, closing any unterminated fallthrough block
    /// cleanly with `Return { value: None }` (for void) or `Unreachable`.
    pub fn finish(mut self, is_void_return: bool, fn_span: Option<SourceSpan>) -> Vec<BasicBlock> {
        let cur_idx = self.current.0 as usize;
        if !self.terminated[cur_idx] {
            self.blocks[cur_idx].terminator = if is_void_return {
                CfgTerminator::Return {
                    value: None,
                    span: fn_span,
                }
            } else {
                CfgTerminator::Unreachable { span: fn_span }
            };
            self.terminated[cur_idx] = true;
        }
        // Any other allocated block that was never terminated stays `Unreachable`.
        self.blocks
    }
}

fn sanitize_ssa_base(name: &str) -> String {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return "__tmp".to_string();
    }
    trimmed.to_string()
}
