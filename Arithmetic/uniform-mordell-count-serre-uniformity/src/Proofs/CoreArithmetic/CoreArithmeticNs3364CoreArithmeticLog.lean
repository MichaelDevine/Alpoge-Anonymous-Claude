import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic1478
import Proofs.CoreArithmetic.CoreArithmeticNs3278MatrixLinearEq

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville

theorem core_arithmetic_prop_of_log_lem_32 (model : IsConvexMeasureExistsPred10) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (st : WittSubspaceNs1034) {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m Q' : ℕ}
    {J t : ℝ} (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (h_step_hyp_45786 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ coreArithmeticDef_1440 2000 T.n ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) :
    CoreArithmeticNs2322.IsPrimeExistsPred106 T s m Q' J := by
  obtain ⟨mvpolyPolyDef_182⟩ := model
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨-, n0, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.val_fld_1744 core_arithmetic_prop_lem_3032 T.n _ _ _ _ J t (CoreArithmeticNs3278.matrix_linear_eq_lem_2356 c hT hK diff_on_diff_exists_lem_8).1 hQ h_eq_hyp_8096 h_step_hyp_45786
  obtain ⟨S, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes, -⟩ := CoreArithmeticNs3278.convex_measure_iff_lem_296 d (ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d) c hT hK diff_on_diff_exists_lem_8 _ s₁ s₂
  exact core_arithmetic_prop_lem_1310 core_arithmetic_prop_lem_3032 st ⟨num, matrix_linear_mem_of_mvpoly_poly_lem_134, hQ, n0, h_eq_hyp_8096, h_step_hyp_45786, sizes⟩ hyp tol

def IsExpLePred30 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * coreArithmeticDef_1440 2000 n ^ 2)

theorem exp_le_lem_160 {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have abelianHeightsDef_526 : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos abelianHeightsDef_526).trans (by linarith)
  have sqrtNormIntegralDef : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, sqrtNormIntegralDef]
  nlinarith [mul_le_mul_of_nonneg_left l1 linear_recurrence_eq_lem_476, mul_le_mul_of_nonneg_right r1 abelianHeightsDef_526.le]

theorem core_arithmetic_prop_lem_1048 (model : IsConvexMeasureExistsPred10) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (st : WittSubspaceNs1034) {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364}
    {m Q' : ℕ} {J : ℝ} (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (matrix_eq_zero_lem_168 : (IsExpLePred30 T.n m : ℝ) ≤ J) :
    CoreArithmeticNs2322.IsPrimeExistsPred106 T s m Q' J := by
  obtain ⟨-, -, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  have linear_recurrence_eq_lem_486 : 1 ≤ coreArithmeticDef_1440 2000 T.n := by unfold coreArithmeticDef_1440; omega
  have mQ : coreArithmeticDef_1512 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold coreArithmeticDef_1512; omega
  unfold IsExpLePred30 at matrix_eq_zero_lem_168
  rw [Nat.cast_pow] at matrix_eq_zero_lem_168
  have h_le_hyp_6702 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have h_le_hyp_15140 : (coreArithmeticDef_1512 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := by linarith
  have ConvexMeasureNs1902 : 0 < J := (pow_pos (by linarith) _).trans_le matrix_eq_zero_lem_168
  have coreArithmeticDef_432 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (coreArithmeticDef_1440 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast linear_recurrence_eq_lem_486)
  have h_log_le_hyp_532 : 200 * (coreArithmeticDef_1440 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) matrix_eq_zero_lem_168
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine core_arithmetic_prop_of_log_lem_32 model core_arithmetic_prop_lem_3032 st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((coreArithmeticDef_1512 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_6702 3)
          have h₂ : (coreArithmeticDef_1512 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ CoreArithmeticNs1878 (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ CoreArithmeticNs1878 (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans matrix_eq_zero_lem_168
    · rw [max_eq_right h]
      exact (exp_le_lem_160 (by linarith) (by linarith)).trans_eq (Real.exp_log ConvexMeasureNs1902)

end Arithmetic2.E.CoreArithmeticNs3364
