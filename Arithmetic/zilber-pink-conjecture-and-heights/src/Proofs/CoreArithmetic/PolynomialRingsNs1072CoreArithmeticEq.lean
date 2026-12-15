import Proofs.ArtinGalois.PolynomialRingsNs1072ConvexMeasureEq
import Proofs.PolynomialRings.PolynomialRingsNs1072MvpolyPolyExp
import Proofs.PolynomialRings.PolynomialRingsNs1072ExpLe18
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Filter PureShimura.L PureShimura.H
open Module (finrank)

open Polynomial in
theorem core_arithmetic_eq_lem_23790 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (red : IsArtinGaloisExistsPred504) (mvpoly_poly_ne_zero_of_finrank_compact_lem : IsMvpolyPolyDerivExistsPred10) (artin_galois_le_lem_820 : IsAbsExistsPred70) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lo : Z.IsMatrixLinearLePred112) (matrix_det_prod_eq_lem_42 : IsExpNormExistsPred26)
    (matrixLinearDef_1292 : IsMvpolyPolyExpExistsPred4) (linear_recurrence_eq_lem_798 : artinGaloisDef_426) (S : WittSubspaceNs1120) : IsCompactNcardNormExistsPred S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := exp_le_lem_18 mvpoly_poly_ne_zero_of_finrank_compact_lem artin_galois_le_lem_820 finrankDef_12 cn lo matrix_det_prod_eq_lem_42 linear_recurrence_eq_lem_798 c b
  obtain ⟨c₀, PP, c0, polynomial_rings_iff_lem_290⟩ := red D
  obtain ⟨k₁, linear_recurrence_eq_lem_486, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := mvpoly_poly_exp_eq_zero_lem (D := D) matrixLinearDef_1292 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := poly_abs_le_lem_8 (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := polynomial_rings_iff_lem_290 y hi.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  obtain ⟨o', ws', md'⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 g o
  have val_fld_3528 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have PolynomialRingsNs1210 : 2 ≤ X₀ := by linarith
  have abelianHeightsDef_526 : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) val_fld_3528 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, core_arithmetic_le_lem_1694, mvpoly_poly_eq_lem_1152⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d) (by linarith) (by linarith) (by
    rw [Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth artinGaloisDef_260 hi ho))
  rw [md'] at mvpoly_poly_eq_lem_1152
  have ArtinGaloisNs2428 : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at core_arithmetic_le_lem_1694 mvpoly_poly_eq_lem_1152 ArtinGaloisNs2428 mono
  have h_step_hyp_4956 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) mvpoly_poly_eq_lem_1152
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N mvpoly_poly_tot_deg_exists_lem_18 n m => ?_⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ws'.ge ⟨mvpoly_poly_tot_deg_exists_lem_18.hom.2 _ o'.1, m⟩
  replace core_arithmetic_le_lem_5742 : arithmeticAction γ x = submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y := core_arithmetic_le_lem_5742
  have IsCoreArithmeticEqPred2272 := (MatrixLinearNs2466.submoduleDef_162 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem hγ))).mul (mvpoly_poly_tot_deg_exists_lem_18.mul (MatrixLinearNs2466.submoduleDef_162 g))
  rw [one_mul, mul_one] at IsCoreArithmeticEqPred2272
  have ex : W.coreArithmeticDef_224 (submoduleDef_162 γ⁻¹ * (α * submoduleDef_162 γ)) y = x := by
    show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ⁻¹ * (α * submoduleDef_162 γ)) *ᵥ y = x
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040, WittSubspaceNs26.matrix_linear_eq_lem_8040, ← core_arithmetic_le_lem_5742, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have matrix_linear_mem_lem_1776 := z _ _ IsCoreArithmeticEqPred2272.hom IsCoreArithmeticEqPred2272.deriv_norm_integral_le_lem_2 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 IsCoreArithmeticEqPred2272.deriv_norm_integral_le_lem_2.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, sum_eq_lem_1098⟩ := (b.sep x x1.1 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at matrix_linear_mem_lem_1776
  rw [← core_arithmetic_le_lem_5742, sum_eq_lem_1098]
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 hΦ s (M.θ 3 x ∘ I)).trans (by rw [matrix_linear_mem_lem_1776, mul_zero])

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
