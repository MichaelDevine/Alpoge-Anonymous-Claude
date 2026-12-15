import Proofs.CoreArithmetic.ECoreArithmeticLePart3

noncomputable section
namespace Arithmetic2.E.CombinatoricsGraphNs232

theorem exp_le_lem_324 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem exp_le_lem_160 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp matrix_linear_exists_lem_1318
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_758]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (exp_le_lem_324 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem log_exp_le_lem_160 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem core_arithmetic_le_lem_5940 : IsLogLePred34 := by
  intro M n J matrix_eq_zero_lem_168
  have h_le_hyp_13582 : (3 : ℝ) ^ TensorLiouvilleNs142 M n ≤ J := by
    have h := matrix_eq_zero_lem_168
    unfold ConvexMeasureNs1716 at h
    push_cast at h
    exact h
  have h_lt_hyp_600 : 0 < J := lt_of_lt_of_le (by positivity) h_le_hyp_13582
  have h_log_le_hyp_354 := log_exp_le_lem_160
  have h_eq_hyp_7114 : (TensorLiouvilleNs142 M n : ℝ) = (coreArithmeticDef_1440 M n : ℝ) ^ 2 + 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 + (coreArithmeticDef_1114 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [TensorLiouvilleNs142]; push_cast; ring
  have h_norm_le_hyp_128 : (TensorLiouvilleNs142 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ TensorLiouvilleNs142 M n) ≤ Real.log J := Real.log_le_log (by positivity) h_le_hyp_13582
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ TensorLiouvilleNs142 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log h_lt_hyp_600).symm
  have hK2 : (0 : ℝ) ≤ (coreArithmeticDef_1440 M n : ℝ) ^ 2 := by positivity
  have prop_fld_212 : (0 : ℝ) ≤ 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 := by positivity
  have val_fld_5594 : (0 : ℝ) ≤ (coreArithmeticDef_1114 M n : ℝ) := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have val_fld_2864 : MatrixLinearNs2180 ≤ Real.log J := by unfold MatrixLinearNs2180; linarith
  have h_log_le_hyp_390 : (10 : ℝ) ^ 30 ≤ Real.log J := val_fld_2864
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ Real.log J := by linarith
  have h_log_le_hyp_678 : Real.log J ^ coreArithmeticDef_1440 M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact exp_le_lem_160 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ coreArithmeticDef_1440 M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 ha) h_log_le_hyp_678
  have hbc : combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n ≤ coreArithmeticDef_1440 M n := by unfold coreArithmeticDef_1440; omega
  have hCK : coreArithmeticDef_1114 M n ≤ coreArithmeticDef_1440 M n := by unfold coreArithmeticDef_1440; omega
  have h_step_hyp_50392 : 10 * (combinatoricsGraphDef_180 M n + 30) ≤ coreArithmeticDef_1440 M n := by unfold coreArithmeticDef_1440; omega
  refine ⟨val_fld_2864, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ combinatoricsGraphDef_180 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ coreArithmeticDef_1512 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold combinatoricsGraphDef_180; omega
  have h_step_hyp_27176 : (M : ℝ) ≤ (coreArithmeticDef_1512 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (coreArithmeticDef_1512 M n : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_62116 : (coreArithmeticDef_1512 M n : ℝ) ≤ 10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (coreArithmeticDef_1512 M n : ℝ)]
  have h_ne_hyp_304 : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, h_le_hyp_14126, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ h_step_hyp_50392⟩

end Arithmetic2.E.CombinatoricsGraphNs232
