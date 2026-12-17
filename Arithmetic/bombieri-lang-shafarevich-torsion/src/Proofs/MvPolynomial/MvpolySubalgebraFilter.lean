import Proofs.General.AuxDefs4
import Proofs.Convex.ConvexMvpolyPolyEqZero

open MvPolynomial

namespace aux_sym_7646

theorem aux_lem_29491 : AuxStruct3 → algHomComplexFrequentlyDef := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g aux_sym_6713
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨ConvexMvpolyNs.aux_sym_283 aux_sym_6713, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := ConvexMvpolyNs.aux_sym_148 b.basis aux_sym_6713
  refine ((ConvexMvpolyNs.aux_sym_2922 d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end aux_sym_7646
