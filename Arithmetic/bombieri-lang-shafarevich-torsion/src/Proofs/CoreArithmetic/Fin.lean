import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.CoreArithmeticNs2252MatrixLinearEq
set_option autoImplicit false

theorem CanonicalHeights.P.fin (hul : CanonicalHeights.IsSubmoduleExistsPred72) : CanonicalHeights.IsMvpolyPolyMatrixEventuallyPred := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, artin_galois_mem_lem_526⟩ := CanonicalHeights.P.CoreArithmeticNs2252.both f.base.polynomial_rings_ne_zero_of_matrix_abs_lem.1 f.base.polynomial_rings_ne_zero_of_matrix_abs_lem.2 f.base.combinatorics_graph_eq_lem_462 f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K IsTensorLiouvilleLePred two => ?_, fun l convexMeasureDef_642 => ?_⟩, ?_⟩
  · obtain ⟨U, N, MatrixLinearNs996, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.matrix_linear_eq_zero_of_norm_lem_2, f.ne, f.val⟩
    exact artin_galois_mem_lem_526 K U N MatrixLinearNs996 hU (fun z a m => ⟨fun p => IsTensorLiouvilleLePred ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l convexMeasureDef_642.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right convexMeasureDef_642 hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
