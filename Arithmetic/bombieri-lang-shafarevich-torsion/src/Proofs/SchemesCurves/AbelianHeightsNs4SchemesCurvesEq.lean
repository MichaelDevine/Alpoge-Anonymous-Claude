import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.SchemesCurves.CoreArithmeticNs3638DetEq324

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 CategoryTheory AlgebraicGeometry

theorem schemes_curves_eq_lem_1654 : CoreArithmeticNs3638 := by
  intro K _ A e m c U t u hu k Z
  obtain ⟨X, h_step_hyp_61992, mvpoly_poly_coeff_eq_lem_106, hact⟩ := CoreArithmeticNs3638.core_arithmetic_prop_lem_2340 hu Z
  obtain ⟨Y, hY⟩ := X.convex_measure_exists_lem_198
  refine ⟨Y, hY.period.trans h_step_hyp_61992, fun a => ?_, fun σ a a' => ?_⟩
  · rw [PolynomialRingsNs1366.matrix_iff_lem_8]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact mvpoly_poly_coeff_eq_lem_106 ▸ (hY.mem_iff b).1 hb
    · intro h
      obtain ⟨l, rfl⟩ := Z.kernel a h
      refine ⟨(fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)), (hY.mem_iff _).2 ?_, ?_⟩
      · rw [mvpoly_poly_coeff_eq_lem_106]
        convert h using 2
        ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, linear_recurrence_eq_of_computable_lem]
      · ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, linear_recurrence_eq_of_computable_lem]
  · rw [hY.prop_fld_1796, AbelianHeightsBoundsNs2.ConvexMeasureNs1152, ← hact, mvpoly_poly_coeff_eq_lem_106]
    exact ⟨fun h => (congrArg ArtinGaloisNs1088.artinGaloisDef_16 h).symm, fun h => ArtinGaloisNs1088.ext h.symm⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
