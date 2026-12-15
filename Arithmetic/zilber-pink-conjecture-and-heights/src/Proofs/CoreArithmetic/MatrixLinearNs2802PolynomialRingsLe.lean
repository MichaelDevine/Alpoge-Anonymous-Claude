import Mathlib

set_option autoImplicit false
namespace MixedShimuraBounds.MatrixLinearNs2802

theorem polynomial_rings_le_lem_468 {h h' R β U P : ℝ} (h_ne_zero_hyp_1158 : 0 ≤ β) (IsArtinGaloisEqPred1428 : 0 ≤ U) (PolynomialRingsNs244 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (matrix_linear_eq_lem_9940 : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u PolynomialRingsNs244
  have artin_galois_le_lem_818 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U IsArtinGaloisEqPred1428]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (artin_galois_le_lem_818 (by linarith))
  have a3 := matrix_linear_eq_lem_9940.trans (artin_galois_le_lem_818 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [artin_galois_le_lem_818 a2, artin_galois_le_lem_818 s0, artin_galois_le_lem_818 (artin_galois_le_lem_818 s0)]))
  linarith [artin_galois_le_lem_818 s0, artin_galois_le_lem_818 (artin_galois_le_lem_818 s0), artin_galois_le_lem_818 (artin_galois_le_lem_818 (artin_galois_le_lem_818 s0))]

theorem abelian_heights_le_lem_14 {h h' hM L s σ δ U W Y lL cont_deriv_norm_eq_lem_4 matrix_deriv_coeff_eq_lem H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h_eq_hyp_7516 : 0 ≤ L) (PolynomialRingsNs994 : 1 ≤ U) (CoreArithmeticNs2152 : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (h_le_hyp_2294 : s ≤ δ) (h_step_hyp_59176 : 1 ≤ δ) (h_le_hyp_9698 : δ ≤ U * X) (MatrixLinearNs1970 : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : cont_deriv_norm_eq_lem_4 ≤ 2) (cH : matrix_deriv_coeff_eq_lem ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (witt_subspace_eq_lem_336 : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (core_arithmetic_exists_lem_182 : 2 * c + 2 + 1 ≤ Q) (matrix_linear_ne_zero_lem_334 : U + 1 ≤ Q)
    (e1 : L ≤ cont_deriv_norm_eq_lem_4 * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (matrix_linear_eq_lem_662 : hM ≤ U * (h' + 1))
    (matrix_linear_eq_lem_9940 : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (matrix_deriv_coeff_eq_lem + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have IsArtinGaloisEqPred1428 : 0 ≤ U := by linarith
  have PolynomialRingsNs1846 : 1 ≤ X := by linarith
  have PolynomialRingsNs1746 : U ≤ U ^ 3 := le_self_pow₀ PolynomialRingsNs994 three_ne_zero
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left MatrixLinearNs1970 IsArtinGaloisEqPred1428, le_mul_of_one_le_left H0 PolynomialRingsNs994]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) PolynomialRingsNs1846
  generalize U * X = D at h_le_hyp_9698 d1 d2
  have D1 : 1 ≤ D := h_step_hyp_59176.trans h_le_hyp_9698
  have matrixLinearDef_936 : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) core_arithmetic_exists_lem_182))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) h_le_hyp_9698 _).trans (pow_le_pow_right₀ D1 (by omega))) CoreArithmeticNs2152
  have coreArithmeticDef_2204 : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have artin_galois_eq_lem_10278 : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_9698 2
  generalize D ^ (2 * c + 2) = G at matrixLinearDef_936 g1 g2
  generalize (Q * X : ℝ) ^ Q = T at matrixLinearDef_936
  have CoreArithmeticNs3954 : 1 ≤ G := by linarith
  have core_arithmetic_le_lem_1694 : Y ≤ W * G := (le_mul_of_one_le_left IsPolynomialRingsExistsPred146 h_step_hyp_59176).trans g2
  have polynomial_rings_lt_lem_158 : 0 ≤ W * G := IsPolynomialRingsExistsPred146.trans core_arithmetic_le_lem_1694
  have h_step_hyp_36044 : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (h_le_hyp_2294.trans h_le_hyp_9698) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have matrix_linear_mem_lem_1776 := mul_le_mul_of_nonneg_left (add_le_add (h_step_hyp_36044 lL (by linarith)) ((mul_le_mul_of_nonneg_right h_le_hyp_2294 IsPolynomialRingsExistsPred146).trans g2)) (IsArtinGaloisEqPred1428.trans PolynomialRingsNs1746)
  have matrix_linear_ne_zero_lem_38 := h_step_hyp_36044 ((3 * (H + U) + 1) / 4) (by linarith)
  have matrix_linear_mem_lem_616 := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have polynomialRingsDef_754 := mul_le_mul PolynomialRingsNs1746 core_arithmetic_le_lem_1694 IsPolynomialRingsExistsPred146 (IsArtinGaloisEqPred1428.trans PolynomialRingsNs1746)
  have h_step_hyp_15942 := le_mul_of_one_le_left IsPolynomialRingsExistsPred146 PolynomialRingsNs994
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : cont_deriv_norm_eq_lem_4 * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [IsConvexMeasureExistsPred82]; linarith
  have linear_recurrence_eq_lem_500 : Y + δ ^ 2 ≤ Z := by rw [IsConvexMeasureExistsPred82]; linarith
  have linear_recurrence_eq_lem_320 : U * Y + δ + matrix_deriv_coeff_eq_lem + U ≤ Z := by rw [IsConvexMeasureExistsPred82]; linarith
  have linear_recurrence_eq_lem_844 : 2 * U * β * Z ≤ T := by
    rw [IsConvexMeasureExistsPred82, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right witt_subspace_eq_lem_336 (by linarith)).trans matrixLinearDef_936
  have MatrixLinearSysNs : 1 ≤ Z := by linarith [one_le_pow₀ h_step_hyp_59176 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have PolynomialRingsNs244 : 1 ≤ P := by linarith
  have TensorLiouvilleNs96 : U ≤ P := by linarith
  have h_le_hyp_11092 : 1 ≤ β := by linarith [one_le_pow₀ PolynomialRingsNs244 (n := 4)]
  have MatrixLinearNs2180 : 0 ≤ h + h' + L := by linarith
  have matrix_linear_eq_lem_4104 : 0 ≤ (h + h' + L) / β := by positivity
  have mvpoly_poly_eq_lem_1986 : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ MatrixLinearNs2180) (IsArtinGaloisEqPred1428.trans PolynomialRingsNs1746)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) matrix_linear_eq_lem_4104))
  have polynomial_rings_eq_lem_4406 : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right TensorLiouvilleNs96 matrix_linear_eq_lem_4104
  have polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_right TensorLiouvilleNs96 h1
  have core_arithmetic_le_lem_4402 := mul_nonneg IsArtinGaloisEqPred1428 matrix_linear_eq_lem_4104
  have val_fld_2500 := mul_nonneg IsArtinGaloisEqPred1428 h1
  have r := polynomial_rings_le_lem_468 (U := Z) matrix_linear_eq_lem_4104 (by linarith) PolynomialRingsNs244 (hβ ▸ polynomial_rings_eq_lem_4406) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) IsArtinGaloisEqPred1428).trans (mul_le_mul_of_nonneg_right TensorLiouvilleNs96 (by linarith))))
    (matrix_linear_eq_lem_9940.trans ((mul_le_mul_of_nonneg_left (by linarith) IsArtinGaloisEqPred1428).trans (mul_le_mul_of_nonneg_right TensorLiouvilleNs96 (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le h_le_hyp_11092 MatrixLinearSysNs
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) PolynomialRingsNs994
  have matrix_linear_le_lem_238 := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) IsArtinGaloisEqPred1428
  exact ⟨by linarith, by linarith⟩
end MixedShimuraBounds.MatrixLinearNs2802
