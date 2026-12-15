module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureLePart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogExpExistsPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe420
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart17
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogPrimeStruct2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

set_option maxHeartbeats 800000 in
theorem log_le_lem_1234 (c c' IsSumEqPred54 cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : LogPrimeStruct2 c c' IsSumEqPred54 cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨matrixLinearDef_164, h_step_hyp_6868⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + IsSumEqPred54 + 1 := ⟨_, rfl⟩
  obtain ⟨h_le_hyp_7594, h_le_hyp_1734⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * IsSumEqPred54 + c' + IsSumEqPred54 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (h_le_hyp_7594 + A) * (c' + IsSumEqPred54 + cH) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs1276, hBg⟩ : ∃ n : ℕ, n = W + h_le_hyp_7594 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs2108, h_ne_zero_hyp_872⟩ : ∃ n : ℕ, n = (CoreArithmeticNs1276 + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs2580, h_step_hyp_29554⟩ : ∃ n : ℕ, n = MatrixLinearNs2108 + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = matrixLinearDef_164 * CoreArithmeticNs2580 := ⟨_, rfl⟩
  obtain ⟨b, supp_coeff_le_of_mvpoly_poly_lem_80⟩ : ∃ n : ℕ, n = matrixLinearDef_164 * W := ⟨_, rfl⟩
  obtain ⟨CardStruct90, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs3878, h_exists_hyp_264⟩ : ∃ n : ℕ, n = matrixLinearDef_164 * (MatrixLinearNs2108 + 1) + CardStruct90 * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have val_fld_3716 : (h_le_hyp_7594 + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have val_fld_2744 : (h_le_hyp_7594 + 1) * IsSumEqPred54 ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_12332 : (h_le_hyp_7594 + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_764 : matrixLinearDef_164 ≤ CoreArithmeticNs3878 := le_trans (Nat.le_mul_of_pos_right matrixLinearDef_164 (by omega : 0 < MatrixLinearNs2108 + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := core_arithmetic_exists_lem_1296
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((log_le_lem_420 (CoreArithmeticNs3878 : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨CoreArithmeticNs3878, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have h_le_hyp_8682 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_step_hyp_61118 : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have h_step_hyp_54232 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_step_hyp_11884 : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have h_step_hyp_37632 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_lt_hyp_156 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_step_hyp_20508 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ matrixLinearDef_164 := ⟨_, rfl⟩
  have val_fld_5822 : 1 ≤ T := by rw [hT]; exact h_step_hyp_37632 matrixLinearDef_164
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_6890 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ val_fld_5822 h
  have h_lt_hyp_1728 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos val_fld_2864 n
  have h_step_hyp_62546 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ val_fld_5822
  have h_step_hyp_4510 : ∀ n : ℕ, n ≤ matrixLinearDef_164 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_step_hyp_20508 n matrixLinearDef_164 h
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have h_le_hyp_15316 : (m : ℝ) ≤ T := by simpa using h_step_hyp_4510 1 (by omega)
  have h_le_hyp_12614 : 200 ≤ T := by linarith
  have h_le_hyp_8896 : (m : ℝ) ^ 2 ≤ T := h_step_hyp_4510 2 (by omega)
  have h_le_hyp_1394 : (m : ℝ) ^ 3 ≤ T := h_step_hyp_4510 3 (by omega)
  have h_step_hyp_62148 : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have h_le_hyp_7550 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using h_le_hyp_6890 1 n h
  obtain ⟨q, hqp, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have h_step_hyp_41626 : (m : ℝ) ^ a < q := by exact_mod_cast polynomial_rings_eq_lem_774
  have h_le_hyp_12590 : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast norm_le_lem_540
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := lt_trans (h_lt_hyp_156 a) h_step_hyp_41626
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using h_step_hyp_20508 1 a (by omega)
  have h_eq_hyp_3954 : (m : ℝ) ≤ q := hua.trans h_step_hyp_41626.le
  have h_le_hyp_1042 : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (h_lt_hyp_156 a).le
    rw [pow_succ]; linarith
  have h_step_hyp_43328 : (q : ℝ) ≤ T := h_le_hyp_1042.trans (h_step_hyp_4510 _ (by omega))
  have h_le_hyp_2338 : (1 : ℝ) ≤ q := by linarith
  have h_step_hyp_56714 : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ h_le_hyp_2338 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have h_log_le_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg h_le_hyp_2338
  have h_log_le_hyp_766 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_1042
    rwa [Real.log_pow] at this
  have h_log_hyp_118 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, h_lt_hyp_1032, h_le_hyp_1548, h_le_hyp_13782, h_mem_hyp_272, h_step_hyp_868, h_log_hyp_70, h_step_hyp_40964, h_exp_le_hyp_154, hKL, htop, h_exp_le_hyp_98, h_abs_le_hyp_20⟩ :=
    log_exp_exists_lem_8 c c' a (by omega) (by omega) h_le_hyp_8682 h_step_hyp_62148 h_step_hyp_41626 h_le_hyp_12590
  have h_step_hyp_4904 : 0 < Real.exp (L * η) := Real.exp_pos _
  have h_zmod_eq_hyp_14 : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 val_fld_2864; linarith
    have := mul_le_mul_of_nonneg_left h1 polynomial_rings_eq_lem_1442.le
    linarith
  have h_le_hyp_7238 : Real.exp (L * η) ≤ T := h_zmod_eq_hyp_14.trans h_step_hyp_43328
  have h_le_hyp_5566 : (K : ℝ) ≤ T := h_abs_le_hyp_20.trans (h_step_hyp_4510 _ (by omega))
  have h_exp_hyp_118 : Real.exp (K * η) ≤ T := h_exp_le_hyp_98.trans (h_step_hyp_4510 _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (CoreArithmeticNs3878 : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_step_hyp_32960 : ∀ N : ℕ, N ≤ CoreArithmeticNs3878 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have h_step_hyp_55998 : ∀ N : ℕ, N ≤ CoreArithmeticNs3878 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_log_hyp_118).trans (h_step_hyp_32960 N h)
  have h_le_hyp_12394 : 2 ≤ ℓ := by have := h_step_hyp_55998 2 (by omega); push_cast at this; linarith
  have h_le_hyp_13276 : 1 ≤ ℓ := by linarith
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith
  have h_le_hyp_13358 : (M : ℝ) + b + 1 ≤ ℓ := by have := h_step_hyp_55998 (M + b + 1) (by omega); push_cast at this; linarith
  have h_cont_hyp_6 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_le_hyp_6858 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_le_hyp_13276 (by omega)
  have h_ne_zero_hyp_256 : ℓ ≤ m := h_le_hyp_6858.trans h_cont_hyp_6
  have h_le_hyp_15336 : 0 ≤ ℓ ^ c := pow_nonneg h_step_hyp_7750 c
  have h_log_le_hyp_156 : Real.log q ≤ ℓ := h_log_le_hyp_766.trans (h_step_hyp_32960 _ (by omega))
  have h_log_height_hyp_12 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact h_step_hyp_32960 matrixLinearDef_164 h_le_hyp_764
  have h_step_hyp_8646 : T ^ MatrixLinearNs2108 = T ^ ((CoreArithmeticNs1276 + A) * 20) * T ^ Z * T := by rw [h_ne_zero_hyp_872, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ MatrixLinearNs2108 := by
    rw [div_inv_eq_mul, h_step_hyp_8646]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left h_le_hyp_12614 (h_lt_hyp_1728 Z).le
    have h4 := mul_le_mul_of_nonneg_right (h_step_hyp_62546 ((CoreArithmeticNs1276 + A) * 20)) (mul_pos (h_lt_hyp_1728 Z) val_fld_2864).le
    have h5 := h_step_hyp_62546 Z
    linarith
  obtain ⟨ω, lo, h_le_hyp_3136, h_exp_hyp_66, h_step_hyp_14172, h_eq_hyp_4898, hΛ⟩ :=
    hx₀ (T ^ MatrixLinearNs2108) (h_step_hyp_61118.trans (h_le_hyp_15316.trans (h_le_hyp_7550 MatrixLinearNs2108 (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (h_lt_hyp_1728 Z)) (inv_le_one_of_one_le₀ (h_step_hyp_62546 Z)) hxx
  have h_le_hyp_4926 : T ^ CoreArithmeticNs1276 ≤ (lo : ℝ) := by
    have h1 := h_le_hyp_6890 (CoreArithmeticNs1276 + 1) MatrixLinearNs2108 (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (h_lt_hyp_1728 CoreArithmeticNs1276).le
    have h3 := h_step_hyp_62546 CoreArithmeticNs1276
    linarith
  have h_le_hyp_9820 : (1 : ℝ) ≤ lo := (h_step_hyp_62546 CoreArithmeticNs1276).trans h_le_hyp_4926
  have h_eq_hyp_4784 : 2 * (lo : ℝ) ≤ T ^ (MatrixLinearNs2108 + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (h_lt_hyp_1728 MatrixLinearNs2108).le
    linarith
  have h_log_hyp_74 : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (MatrixLinearNs2108 + 1)) := Real.log_le_log (by linarith) h_eq_hyp_4784
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (h_step_hyp_32960 _ (by omega))
  have h_step_hyp_11766 : T ^ ((CoreArithmeticNs1276 + A) * 20) ≤ ω.Λ := by
    have hz := (h_lt_hyp_1728 Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ MatrixLinearNs2108 / 40 = T ^ ((CoreArithmeticNs1276 + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [h_step_hyp_8646]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (h_lt_hyp_1728 ((CoreArithmeticNs1276 + A) * 20)).le
    linarith
  have hP1 : (T ^ h_le_hyp_7594 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_hyp_6890 _ _ val_fld_3716
  have hP2 : (T ^ h_le_hyp_7594 * T) ^ IsSumEqPred54 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_hyp_6890 _ _ val_fld_2744
  have h_eq_hyp_1636 : (T ^ h_le_hyp_7594 * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_le_hyp_6890 _ _ h_le_hyp_12332
  have h_le_hyp_9338 : T ^ W ≤ T ^ CoreArithmeticNs1276 := h_le_hyp_6890 _ _ (by omega)
  have h_le_hyp_3238 : T ^ W ≤ (lo : ℝ) := h_le_hyp_9338.trans h_le_hyp_4926
  have h_le_hyp_6904 : T ^ W ≤ ω.Λ := h_le_hyp_9338.trans ((h_le_hyp_6890 _ _ (by omega)).trans h_step_hyp_11766)
  have h_le_hyp_8164 : 1 ≤ T ^ W := h_step_hyp_62546 W
  have h_step_hyp_52746 : T ^ CoreArithmeticNs2580 = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have h_eq_hyp_5354 : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X h_step_hyp_61424 hX =>
    core_arithmetic_le_lem_1836 val_fld_5822 hu0.le h_eq_hyp_3954 h_eq_hyp_4784 (by rw [← h_step_hyp_29554, h_step_hyp_52746]) h_step_hyp_61424 hX
  obtain ⟨val_fld_2632, h_step_hyp_63084⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + val_fld_2632 + b := ⟨_, rfl⟩
  have h_step_hyp_46360 : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X h_step_hyp_61424 hX =>
    core_arithmetic_le_lem_170 val_fld_5822 hu0.le h_eq_hyp_3954 h_le_hyp_2338 (by linarith) h_eq_hyp_4784 (by rw [← h_step_hyp_29554, h_step_hyp_52746]) h_step_hyp_61424 hX (by omega)
  have h_le_hyp_10498 : (T ^ h_le_hyp_7594 * T) ^ IsSumEqPred54 ≤ (q : ℝ) ^ b := by
    calc (T ^ h_le_hyp_7594 * T) ^ IsSumEqPred54 ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, supp_coeff_le_of_mvpoly_poly_lem_80]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le h_eq_hyp_3954 b
  have h_exp_hyp_142 : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one h_le_hyp_15336
  have h_le_hyp_14672 : (k : ℝ) ≤ (CardStruct90 : ℝ) * m := by
    rw [hk, h_step_hyp_63084, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have h_log_le_hyp_1086 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((CardStruct90 : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul h_le_hyp_14672 h_log_le_hyp_766 h_log_le_hyp_608 (by positivity)
      _ = (m : ℝ) * (((CardStruct90 * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (h_step_hyp_32960 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_hyp_13276 (by norm_num)) hu0.le
  have h_log_le_hyp_1184 : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 h_ne_zero_hyp_256 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [h_log_le_hyp_1086, h2, h3, h_le_hyp_1394]
  have hnb : ((val_fld_2632 + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((val_fld_2632 + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [h_step_hyp_63084]; push_cast
      have := mul_le_mul_of_nonneg_right h_le_hyp_12394 h_le_hyp_15336
      linarith
    calc ((val_fld_2632 + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 h_log_le_hyp_156 h_log_le_hyp_608 (mul_nonneg h_step_hyp_7750 h_le_hyp_15336)
      _ = ℓ ^ (c + 2) := by ring
  have val_fld_1674 : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := h_zmod_eq_hyp_14.trans h_le_hyp_12590
  have h_log_height_sum_hyp := (core_arithmetic_le_lem_5702 (c := c) (c' := c') (h_le_hyp_7594 := h_le_hyp_7594) hu0.le h_le_hyp_15316 (by linarith) h_step_hyp_4904.le h_le_hyp_7238
    (mul_nonneg (Nat.cast_nonneg k) h_log_le_hyp_608) h_log_le_hyp_1184 h_step_hyp_7750 (h_cont_hyp_6.trans h_le_hyp_15316)).trans (h_le_hyp_6890 (c' + h_le_hyp_7594 + c + 5) CoreArithmeticNs1276 (by omega))
  have h_eq_hyp_5212 := core_arithmetic_le_lem_1678 (β := T ^ h_le_hyp_7594) (by linarith) hu0 (h_lt_hyp_1728 h_le_hyp_7594).le h_step_hyp_4904.le val_fld_1674
    (h_step_hyp_4510 (a + c + 2) (by omega))
  have h_prod_le_hyp_14 : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (core_arithmetic_le_lem_1646 (by linarith) h_step_hyp_4904.le val_fld_1674).trans (le_of_eq (by rw [hT, h_step_hyp_6868]))
  have h_step_hyp_53144 : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_54232 hu0.le
    linarith
  have h_mem_hyp_2526 : 4 * ((m : ℝ) ^ 2 * (T ^ h_le_hyp_7594 * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ h_le_hyp_7594 * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ h_le_hyp_7594 * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ h_le_hyp_7594 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ h_le_hyp_7594 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_lt_hyp_1728 h_le_hyp_7594).le
  have h_step_hyp_63368 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (h_log_hyp_74.trans h_ne_zero_hyp_256) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have h_step_hyp_47444 : T ≤ T ^ CoreArithmeticNs1276 := h_le_hyp_7550 CoreArithmeticNs1276 (by omega)
  have h_ideal_eq_hyp_18 : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ val_fld_2864 (h_le_hyp_7550 A hA1)
  have h_le_hyp_3706 : (T ^ h_le_hyp_7594)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_lt_hyp_1728 _) (h_le_hyp_6890 _ _ (by omega))
  have h_le_hyp_2254 : (T ^ CoreArithmeticNs1276 / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact h_step_hyp_11766
  obtain ⟨sc, h_step_hyp_59734, h_step_hyp_39998, h_eq_hyp_9500, h_le_hyp_1006, h_step_hyp_35210, h_eq_hyp_3642, h_step_hyp_21584, h_step_hyp_35080⟩ := core_arithmetic_eq_of_log_lem_6 ω h_eq_hyp_4898 (by omega)
    h_step_hyp_63368 (by linarith) h_step_hyp_47444 (inv_pos.2 (h_lt_hyp_1728 A)) h_ideal_eq_hyp_18 (inv_pos.2 (h_lt_hyp_1728 h_le_hyp_7594)) h_le_hyp_3706 h_le_hyp_2254
  obtain ⟨sc₁, h_ne_zero_hyp_1156, h_mem_hyp_3100, h_ideal_le_hyp_20, h_step_hyp_19634, h_deriv_norm_le_hyp, h_le_hyp_9454, h_step_hyp_28314, h_step_hyp_47854⟩ := core_arithmetic_eq_of_log_lem_6 ω h_eq_hyp_4898 le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) h_step_hyp_47444 (inv_pos.2 (h_lt_hyp_1728 A)) h_ideal_eq_hyp_18
    (inv_pos.2 (h_lt_hyp_1728 h_le_hyp_7594)) h_le_hyp_3706 h_le_hyp_2254
  obtain ⟨g, h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130⟩ : ∃ g : CoreArithmeticNs2422, g.β = T ^ h_le_hyp_7594 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_le_hyp_7594, η, K, h_lt_hyp_1728 h_le_hyp_7594, h_lt_hyp_1032, h_le_hyp_1548⟩, rfl, rfl, rfl⟩
  have h_mem_hyp_874 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_hyp_7594 → (T ^ h_le_hyp_7594 * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → ArtinGaloisNs1314 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold ArtinGaloisNs1314
    rw [h_step_hyp_21130, h_mem_hyp_2110, h_lt_hyp_672, h_step_hyp_21584, h_step_hyp_59734, h_step_hyp_35080, Nat.floor_natCast]
    exact ⟨h_le_hyp_5566.trans h1, h_exp_hyp_118.trans h1, h2, h3.trans h_le_hyp_3238, h3.trans h_le_hyp_6904, rfl, h_step_hyp_14172.convex_measure_le_lem_586 h4, le_rfl⟩
  have h_card_lt_hyp : ∀ j : ℕ, j ≤ A → (T ^ h_le_hyp_7594 * T) ^ j ≤ T ^ W → ConvexMeasureNs326 j sc g := fun j hj h3 => by
    unfold ConvexMeasureNs326
    rw [h_le_hyp_1006, h_lt_hyp_672, h_step_hyp_35210, h_eq_hyp_9500]
    refine ⟨⟨inv_anti₀ (h_lt_hyp_1728 j) (h_le_hyp_6890 _ _ hj), le_rfl⟩, h_mem_hyp_874 j T le_rfl (h_le_hyp_6890 _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (h_lt_hyp_1728 j) (h_le_hyp_6890 _ _ (by omega))
  have h_mem_hyp_672 : T ≤ T ^ A := h_le_hyp_7550 A hA1
  have h_le_hyp_4040 : (T ^ A) ^ cH ≤ T ^ h_le_hyp_7594 := by rw [← pow_mul]; exact h_le_hyp_6890 _ _ (by omega)
  have h_step_hyp_56604 : ArtinGaloisNs1314 cH sc g (T ^ A) :=
    h_mem_hyp_874 cH (T ^ A) h_mem_hyp_672 h_le_hyp_4040 h_eq_hyp_1636
      (inv_anti₀ (pow_pos (h_lt_hyp_1728 A) cH) (by rw [← pow_mul]; exact h_le_hyp_6890 _ _ (by omega)))
  have h_le_hyp_1902 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ h_le_hyp_8164 (by omega)
  have h_le_hyp_4640 : ∀ j : ℕ, 0 ≤ (T ^ h_le_hyp_7594 * T) ^ j := fun j => (pow_pos (mul_pos (h_lt_hyp_1728 h_le_hyp_7594) val_fld_2864) j).le
  have h_le_hyp_11774 : 0 ≤ (T ^ h_le_hyp_7594 * T ^ A) ^ cH := (pow_pos (mul_pos (h_lt_hyp_1728 h_le_hyp_7594) (h_lt_hyp_1728 A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      val_fld_2632 := val_fld_2632,
      k := k,
      T' := T ^ A,
      n_eq := h_step_hyp_39998, n₁ := h_mem_hyp_3100, ω₁ := h_ne_zero_hyp_1156.trans h_step_hyp_59734.symm, T₁ := h_ideal_le_hyp_20.trans h_eq_hyp_9500.symm,
      e₁ := h_step_hyp_19634.trans h_le_hyp_1006.symm, τ₁ := h_deriv_norm_le_hyp.trans h_step_hyp_35210.symm, G₁ := h_le_hyp_9454.trans h_eq_hyp_3642.symm,
      lo₁ := h_step_hyp_28314.trans h_step_hyp_21584.symm, Y₁ := h_step_hyp_47854.trans h_step_hyp_35080.symm, prop_fld_1218 := h_step_hyp_11884, prop_fld_1668 := h_le_hyp_12394,
      artin_galois_le_lem_1012 := by rw [h_step_hyp_35080, h_step_hyp_21584]; linarith,
      val_fld_244 := h_card_lt_hyp c' (by omega) hP1,
      log_sqrt_le_fld := by rw [h_step_hyp_35080]; exact h_log_hyp_74,
      prop_fld_1780 := h_ne_zero_hyp_256, prop_fld_852 := h_cont_hyp_6,
      prop_fld_1322 := by rw [h_mem_hyp_2110]; exact h_le_hyp_13782,
      prop_fld_1096 := by rw [h_mem_hyp_2110]; exact h_step_hyp_40964,
      exp_le_fld_14 := by rw [h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130]; exact h_mem_hyp_2526,
      prop_fld_304 := by rw [h_eq_hyp_9500]; exact h_step_hyp_4510 c' (by omega),
      prop_fld_550 := by rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500]; exact h_step_hyp_46360 _ (h_le_hyp_4640 c') (hP1.trans h_le_hyp_1902),
      log_le_fld_26 := h_log_le_hyp_1086,
      prop_fld_1134 := fun n _ => by
        rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500]
        exact ⟨(h_eq_hyp_5354 _ (h_le_hyp_4640 c') hP1).trans (h_step_hyp_56714 _ _ (by omega)), h_exp_hyp_142.trans (h_step_hyp_56714 _ _ (by omega))⟩,
      val_fld_6252 := h_card_lt_hyp IsSumEqPred54 (by omega) hP2,
      prop_fld_2394 := by rw [h_eq_hyp_9500]; exact h_step_hyp_43328,
      core_arithmetic_ne_lem_180 := by rw [h_step_hyp_21130]; exact hKL,
      exp_le_fld_16 := by rw [h_mem_hyp_2110, h_eq_hyp_9500]; exact h_step_hyp_868,
      prop_fld_530 := by rw [h_lt_hyp_672, h_eq_hyp_9500]; exact h_le_hyp_10498,
      prop_fld_1902 := by rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500]; exact (h_eq_hyp_5354 _ (h_le_hyp_4640 IsSumEqPred54) hP2).trans (h_step_hyp_56714 _ _ (by omega)),
      artin_galois_le_lem_1336 := by omega,
      log_le_fld_88 := by rw [h_eq_hyp_9500]; exact h_log_le_hyp_1184,
      prop_fld_220 := by
        rw [h_step_hyp_35080, h_lt_hyp_672, h_eq_hyp_9500, pow_mul (T ^ h_le_hyp_7594 * T) IsSumEqPred54]
        exact h_step_hyp_46360 _ (pow_nonneg (h_le_hyp_4640 IsSumEqPred54) _) (pow_le_pow_left₀ (h_le_hyp_4640 IsSumEqPred54) hP2 _),
      witt_subspace_le_lem_648 := by
        rw [h_lt_hyp_672]; exact (pow_le_pow_left₀ hu0.le h_le_hyp_15316 _).trans (h_le_hyp_6890 _ _ (by omega)),
      sum_prop_of_mvpoly_poly_lem_4 := by rw [h_lt_hyp_672, h_mem_hyp_2110, h_eq_hyp_3642]; exact h_log_height_sum_hyp,
      depth_le := by rw [h_lt_hyp_672, h_mem_hyp_2110, h_eq_hyp_9500]; exact h_eq_hyp_5212,
      prop_fld_362 := by rw [h_eq_hyp_9500]; exact h_mem_hyp_672,
      prop_fld_1946 := by rw [h_le_hyp_1006],
      val_fld_5444 := h_step_hyp_56604,
      prop_fld_1576 := by rw [h_lt_hyp_672, h_eq_hyp_3642]; exact h_eq_hyp_1636.trans h_le_hyp_9338,
      prop_fld_310 := by rw [h_step_hyp_35210]; exact inv_anti₀ (pow_pos (h_lt_hyp_1728 A) cH) h_le_hyp_4040,
      prop_fld_836 := by rw [h_lt_hyp_672, h_step_hyp_35210],
      prop_fld_1104 := by rw [h_step_hyp_35080, h_lt_hyp_672]; exact h_step_hyp_46360 _ h_le_hyp_11774 (h_eq_hyp_1636.trans h_le_hyp_1902),
      prop_fld_828 := by rw [h_step_hyp_35080, h_lt_hyp_672]; exact (h_eq_hyp_5354 _ h_le_hyp_11774 h_eq_hyp_1636).trans (h_step_hyp_56714 _ _ (by omega)),
      schemes_curves_le_lem_160 := by rw [h_mem_hyp_2110, h_eq_hyp_9500]; exact h_prod_le_hyp_14,
      log_le_fld_62 := by rw [h_mem_hyp_2110]; exact h_log_hyp_70,
      prop_fld_276 := by rw [h_mem_hyp_2110]; exact h_mem_hyp_272,
      log_le_fld_82 := hnb,
      log_abs_le_lem_82 := by rw [h_eq_hyp_9500]; exact h_log_height_hyp_12,
      exp_le_fld_6 := by rw [h_mem_hyp_2110]; exact h_exp_le_hyp_154,
      prop_fld_1268 := by rw [h_eq_hyp_9500]; exact h_step_hyp_53144 }, hℓ.le⟩

end AnalyticZeroFree
