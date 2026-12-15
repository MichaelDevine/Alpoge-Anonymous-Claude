import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.PolynomialRingsNs2052PolyEq2

open MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_6596 : CoreArithmeticNs14 → IsMatrixLinearFrequentlyPred2 := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g matrixLinearDef_936
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨PolynomialRingsNs2052.IsConvexMeasureExistsPred2 matrixLinearDef_936, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := PolynomialRingsNs2052.discr_finrank_dvd_lem b.basis matrixLinearDef_936
  refine ((PolynomialRingsNs2052.sumDef_184 d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end ProjectiveVarieties
