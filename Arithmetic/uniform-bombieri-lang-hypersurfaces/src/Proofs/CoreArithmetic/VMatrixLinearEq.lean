import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.PolynomialRings.VAbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs1494.V
open UniformBounds
open DynamicalSetting (ArtinGaloisStruct462)
theorem matrix_linear_eq_zero_of_norm_lem_2 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sub : UniformBounds.IsMatrixLinearEqPred912) (down : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (pow : UniformBounds.ArtinGaloisStruct596) (cmp : UniformBounds.IsMatrixLinearEqPred1446) (galois_mem_lem_4 : UniformBounds.CoreArithmeticNs4000) : UniformPoints2.V.IsSuppCoeffTotDegExistsPred := by
  intro val_iff_lem_160 sum_eq_of_matrix_lem_116 matrix_linear_exists_lem_284 en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ polynomial_rings_eq_lem_2166 g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  have := submoduleDef_248 k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine ideal_exists_of_prime_lem (q := ArtinGaloisStruct462) (s := s) sub down sum_iff_lem_44 pow cmp galois_mem_lem_4 (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ val_fld_6330 d₀ h_step_hyp_46284 g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ polynomial_rings_eq_lem_2166 g
  have := submoduleDef_248 ArtinGaloisStruct462 k₀
  have := submoduleDef_248 k₀ Ω₀
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := d₀.ArtinGaloisStruct2
  obtain ⟨D, mvpolyPolyDerivDef_68, -⟩ := (matrixLinearDef_1116 Ω₀ R₀ polynomial_rings_exists_lem_690 _ y₀ polynomial_rings_eq_lem_4406).1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := finrank_val_exists_of_mvpoly_poly_lem d₀.polynomial_rings_eq_lem_3548 d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (matrix_linear_exists_lem_284 (sum_eq_of_matrix_lem_116 val_iff_lem_160) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986 mvpolyPolyDerivDef_68 h_step_hyp_46284 g₀ ⟨c1.trans c2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, val_fld_6330, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩
  exact ⟨m, m0, (abelian_heights_le_lem_14 rfl u).trans hn, h⟩
end UniformPoints2.MatrixLinearNs1494.V
