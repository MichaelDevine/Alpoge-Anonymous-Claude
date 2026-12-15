import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.MatrixLinear.VMatrixLinearMatrix
import Proofs.MatrixLinear.VComplexAnalyticEq

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints2.ArtinGaloisNs2566.V
open IntermediateField Set Filter UniformBounds UniformBounds.ArtinGaloisNs2274 MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs800.AbelianHeightsNs408
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844
open DynamicalSetting (ArtinGaloisStruct462)

theorem sum_eq_of_matrix_lem_116 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (pow : UniformBounds.ArtinGaloisStruct596) (artin_galois_eq_lem_6736 : UniformBounds.PolynomialRingsStruct412) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_lem_526 : UniformPoints2.V.IsPolynomialRingsEventuallyPred2) : UniformPoints2.V.IsPolynomialRingsEqPred412 := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg polynomial_rings_eq_lem_2166
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := abelian_heights_le_lem_14 (Fintype.card κ)
  have convexMeasureDef_642 : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm convexMeasureDef_642
  obtain ⟨g, z, matrixLinearDef_936, hz, MatrixLinearSizeNs, complexAnalyticDef_58⟩ := polynomial_rings_eq_lem_4130 hD.fg hD.tb (CombinatoricsGraphNs470 D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, matrixDef_8 _ ha, b, matrixDef_8 _ hb, rfl⟩)))) fun sj => submodule_iff_lem_30.2 fun O o => (mvpoly_poly_eq_lem_1152 o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := artin_galois_prop_lem_526 Ω R τ κ t y D h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 gt W hW z l convexMeasureDef_642 g matrixLinearDef_936 (artin_galois_prop_lem_1352 tb MatrixLinearSizeNs) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := matrix_linear_prop_of_matrix_lem matrixLinearDef_1116 pow artin_galois_eq_lem_6736 h_step_hyp_28236 tb hD polynomial_rings_eq_lem_2166 hW (matrix_linear_eq_lem_10882 Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, artin_galois_prop_of_mvpoly_poly_lem_186 li complexAnalyticDef_58 h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end UniformPoints2.ArtinGaloisNs2566.V
