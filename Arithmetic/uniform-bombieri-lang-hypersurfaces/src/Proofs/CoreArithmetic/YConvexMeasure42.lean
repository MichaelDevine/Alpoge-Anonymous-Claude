import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.WMvpolyPolyTot
import Proofs.PolynomialRings.YCoreArithmetic12
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints2.CoreArithmeticNs3372.Y
open MatrixLinearNs2212 UniformPoints2.W
theorem convexMeasureDef_42 (matrixLinearDef_184 : UniformPoints2.Y.CoreArithmeticNs192) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) (ids : MatrixLinearNs2212.IsArtinGaloisMemPred30) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) : UniformPoints2.Y.CoreArithmeticNs1734 := by
  obtain ⟨C, hC, matrixLinearDef_184⟩ := matrixLinearDef_184
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := AbelianHeightsNs314.matrix_linear_exists_lem_20 (k := 19) (UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 40 (g + g)) (.add (j := 0) (x := g) .coreArithmeticDef_56 .coreArithmeticDef_56)
    exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 4 _) (.add (.matrix_linear_exists_lem_20 (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (core_arithmetic_le_lem_1462 _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := core_arithmetic_le_lem_1444
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, polynomial_rings_le_lem_1128, i, h⟩ := convexMeasureDef_26 ids deriv_norm_integral_le_lem_2 s gt nb e
    obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mvpoly_poly_eq_lem matrix_linear_eq_of_mvpoly_poly_lem_274 h_step_hyp_45510 (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => core_arithmetic_ne_zero_lem_70 y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := sum_exists_of_lin_indep_lem g
    choose y' hy using fun i => linear_recurrence_eq_lem_228 _ (m (e i))
    refine (matrixLinearDef_184 _ E _ (s.1.trans l) _ x T a1 a2 a3 polynomial_rings_le_lem_1128 F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := ArtinGaloisNs2964.artin_galois_le_lem_988 (le_self_add (b := U 40 (g + g))) (ArtinGaloisNs2964.WittSubspaceNs1056.polynomial_rings_eq_lem_3498 φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := linear_recurrence_eq_lem_836 (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end UniformPoints2.CoreArithmeticNs3372.Y
