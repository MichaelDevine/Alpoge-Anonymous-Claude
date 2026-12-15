import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem polynomial_rings_eq_lem_3224 : PrimeStruct138 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok h_eq_hyp_4572
  obtain ⟨π, e, χ, hd, h_integral_hyp_32, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, matrix_linear_mem_lem_1702⟩ := hl _ D m.a.T m.a.rep fun I β => m.core_arithmetic_prop_lem_2 h_eq_hyp_4572 I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) ok.ε_pos.le
  have val_fld_4070 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.abelian_heights_eq_lem_1160]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.prop_fld_1190]
  obtain ⟨μ, hμ⟩ := MatrixLinearNs1766.mvpoly_poly_eq_lem_1032 (K := AlgClosureLoc6 p) ν fun β β' =>
    MatrixLinearNs1766.matrix_linear_prop_lem_2228 m.a.rep (hν.convex_measure_eq_zero_lem_1016 β) (hν.convex_measure_eq_zero_lem_1016 β')
  obtain ⟨b, hb⟩ := MatrixLinearNs1766.sum_exists_lem (π P.N) {a | matrixLinearDef_1512 p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, h_integral_hyp_32, matrix_linear_mem_lem_1702⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
