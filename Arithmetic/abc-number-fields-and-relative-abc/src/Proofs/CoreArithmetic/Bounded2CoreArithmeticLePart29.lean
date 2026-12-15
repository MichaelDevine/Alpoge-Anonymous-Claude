import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLogPart3
import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField Module
open Arithmetic2.E (coreArithmeticDef_1512)

private theorem core_arithmetic_le_lem_4108 {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)

private theorem core_arithmetic_le_lem_3760 {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h

private theorem core_arithmetic_le_lem_570 {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := core_arithmetic_le_lem_4108 h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le

private theorem core_arithmetic_le_lem_504 {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (h_le_hyp_11888 : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have h_le_hyp_15328 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have h_le_hyp_6752 : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ h_le_hyp_15328]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := core_arithmetic_le_lem_4108 h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega

private theorem finrank_log_le_lem_22 (F : Type) [Field F] [NumberField F] :
    (zmod_eq_of_measurable_lem F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have h_step_hyp_27402 : (zmod_eq_of_measurable_lem F : ℝ) = k + 2 := by
    unfold zmod_eq_of_measurable_lem
    rw [hk]
    push_cast
    ring
  rw [h_step_hyp_27402]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith

private theorem matrix_linear_prop_of_poly_inj_lem {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (h_le_hyp_3318 : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) :
    Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)

private theorem discr_log_abs_le_lem_54 {n X U : ℕ} (hX : 100 ≤ X) (h_le_hyp_11888 : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (coreArithmeticDef_1512 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have h_mem_hyp_942 : coreArithmeticDef_1512 2000 n ≤ n + 2000 := by
    unfold coreArithmeticDef_1512
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have h_le_hyp_9510 : coreArithmeticDef_1512 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (coreArithmeticDef_1512 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 :=
        Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left h_le_hyp_9510 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]

private theorem core_arithmetic_le_lem_934 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr

private theorem core_arithmetic_le_lem_3134 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (h_step_hyp_9670 : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [h_step_hyp_9670]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_934 ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by
      push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃)
        (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)

private theorem log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_lem_16 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]

private theorem finrank_log_le_lem_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ logDef_62 F ∧
      logDef_62 F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * discrFinrankLogDef_4 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := log_le_lem_1510 F
  have e : Real.log (3 * finrankExpDef_4 F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
    unfold finrankExpDef_4
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have h_log_le_hyp_170 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold logDef_62
  rw [e]
  constructor <;> linarith

private theorem core_arithmetic_le_lem_4674 {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega

private theorem matrix_linear_le_lem_2 {q u b a D s f e J : ℝ} (hq : 0 ≤ q) (hs : s ≤ 5 * a + 2 * D)
    (h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + f) (h₁ : 5 * a + 9 * a ^ 2 + f ≤ u ^ 3) (h_eq_hyp_3954 : q ≤ u)
    (h₃ : 3 * q ≤ b) (hD : 0 ≤ D) (h_step_hyp_13926 : u ^ 4 ≤ e) (matrix_eq_zero_lem_168 : b * D + e ≤ J) :
    q * (s + (9 * a ^ 2 + D) + f) ≤ J := by
  have hu : 0 ≤ u := hq.trans h_eq_hyp_3954
  have h₄ := mul_le_mul_of_nonneg_left hs hq
  have h₅ : q * (5 * a + 9 * a ^ 2 + f) ≤ u ^ 4 :=
    calc q * (5 * a + 9 * a ^ 2 + f) ≤ u * u ^ 3 := mul_le_mul h_eq_hyp_3954 h₁ h₀ hu
      _ = u ^ 4 := by ring
  have h₆ := mul_le_mul_of_nonneg_right h₃ hD
  linarith

private theorem inj_iff_lem {w s ℓ a D u b e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (h_step_hyp_24928 : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (h_step_hyp_13926 : u ^ 14 ≤ e) (he : 0 ≤ e) (hb : 1 ≤ b) (hD : 0 ≤ D) (matrix_eq_zero_lem_168 : b * D + e ≤ J) :
    4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₁ := mul_le_mul_of_nonneg_right hb hD
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring

theorem core_arithmetic_le_lem_3642 : IsCoreArithmeticEqPred2374 := by
  intro F _ _ n m J hn hnm matrix_eq_zero_lem_168
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Arithmetic2.E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, polynomialRingsDef_530 n = E := ⟨_, rfl⟩
  obtain ⟨B, val_fld_3706⟩ : ∃ B, polynomialRingsDef_912 n m = B := ⟨_, rfl⟩
  have h_step_hyp_9670 : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← val_fld_3706, polynomialRingsDef_912, hE, ← hQ]
    congr 1
    ring
  unfold finrankLogDef_10 at matrix_eq_zero_lem_168
  rw [hE, val_fld_3706] at matrix_eq_zero_lem_168
  rw [hQ, val_fld_3706]
  have h_le_hyp_14782 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have h_le_hyp_12842 : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have h_le_hyp_4534 : n ≤ Q := by omega
  have val_fld_1100 : n + 4 ≤ K := by
    rw [← hK, Arithmetic2.E.CoreArithmeticNs3914.coreArithmeticDef_50]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have h_le_hyp_13602 : 100 ≤ E := by
    rw [h_step_hyp_9670]
    nlinarith
  have h_le_hyp_488 : 12000 * n * K ≤ E := by
    rw [h_step_hyp_9670]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, h_step_hyp_7092⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, h_step_hyp_33764⟩ : ∃ D, discrFinrankLogDef_4 F = D := ⟨_, rfl⟩
  rw [h_step_hyp_7092, h_step_hyp_33764] at matrix_eq_zero_lem_168
  have ha : 1 ≤ a := h_step_hyp_7092 ▸ finrank_log_le_lem_16 F
  have hD : 0 ≤ D := h_step_hyp_33764 ▸ log_le_lem_1510 F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have h_step_hyp_27402 : zmod_eq_of_measurable_lem F ≤ 3 * c := by
    have h := finrank_log_le_lem_22 F
    rw [h_step_hyp_7092] at h
    have h' : (zmod_eq_of_measurable_lem F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have h_le_hyp_3318 : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have h_subset_hyp_160 : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_le_hyp_14782
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_le_hyp_12842
  have h_le_hyp_9488 : 100 ≤ X := h_le_hyp_14782.trans h_le_hyp_3318
  have h_le_hyp_11888 : n ≤ X := h_le_hyp_4534.trans h_le_hyp_3318
  have h_step_hyp_30444 : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X h_le_hyp_9488
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have h_le_hyp_7266 : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_hyp_10292 : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans h_le_hyp_7266
  have h_le_hyp_12726 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have h_le_hyp_9120 : (400 : ℝ) ≤ U := by exact_mod_cast h_le_hyp_12726
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * zmod_eq_of_measurable_lem F ^ 2 = V := ⟨_, rfl⟩
  have h_le_hyp_5866 : 2 ≤ zmod_eq_of_measurable_lem F := by
    unfold zmod_eq_of_measurable_lem
    omega
  have h_le_hyp_10942 : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * zmod_eq_of_measurable_lem F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have h_le_hyp_2052 : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * zmod_eq_of_measurable_lem F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ core_arithmetic_le_lem_3760 (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ core_arithmetic_le_lem_3760 (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := core_arithmetic_le_lem_504 h_le_hyp_9488 hn h_le_hyp_11888 (hU ▸ hp₁)
  have h_card_hyp_132 : ∀ r : ℕ, r ≤ 40 * n * zmod_eq_of_measurable_lem F →
      Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 :=
      core_arithmetic_le_lem_4674 hr h_step_hyp_27402 (by rw [← mul_assoc]; exact hnc) h_le_hyp_9488
    exact hU ▸ matrix_linear_prop_of_poly_inj_lem hn (by omega) h_le_hyp_3318 h_le_hyp_10942 hpX hr₂
  have h_eq_hyp_322 : (U : ℝ) ^ (60 * K) ≤ B * a ^ E :=
    core_arithmetic_le_lem_934 ha hca (by omega) h_le_hyp_488 hB (hX ▸ hU)
  have hB₁ : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := hB ▸ Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hJs : (B : ℝ) * D + B * a ^ E ≤ J := by
    rw [← mul_add]
    exact matrix_eq_zero_lem_168
  have hBD : 0 ≤ (B : ℝ) * D := mul_nonneg (by linarith) hD
  obtain ⟨t, hUt, cardSumDef_10, h_le_hyp_13234⟩ := EffectiveAbcEngine.core_arithmetic_eq_lem_18876 n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (core_arithmetic_le_lem_3134 ha hca (by omega) (by omega) h_step_hyp_9670 hB (hX ▸ hU)).trans (by linarith))
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have h_step_hyp_31472 : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU₁ (by norm_num)
  have h_lt_hyp_20 : 400 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
    rw [show (U : ℝ) ^ 3 = U * U ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h_le_hyp_9120 (by positivity)
  have h_le_hyp_8378 : (U : ℝ) ^ 4 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have h_le_hyp_986 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have h_step_hyp_62848 : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_le_hyp_2134 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨h_eq_hyp_2056, hS₁⟩ := finrank_log_le_lem_6 F
  rw [h_step_hyp_7092, h_step_hyp_33764] at hS₁
  have prop_fld_480 : finrankLogDef_16 F = 9 * a ^ 2 + D := by
    rw [← h_step_hyp_7092, ← h_step_hyp_33764]
    rfl
  have h_eq_hyp_4292 : coreArithmeticDef_722 F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * zmod_eq_of_measurable_lem F ≤ X ^ 2 :=
      calc 100 * n * zmod_eq_of_measurable_lem F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ h_step_hyp_27402
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := h_step_hyp_30444
    have h₂ : (100 * n * zmod_eq_of_measurable_lem F) ^ (n + 3) ≤ U :=
      calc (100 * n * zmod_eq_of_measurable_lem F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold coreArithmeticDef_722
    exact_mod_cast h₂
  have h_le_hyp_10938 : 0 ≤ coreArithmeticDef_722 F n := by
    unfold coreArithmeticDef_722
    positivity
  have h_le_hyp_1918 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U :=
      hU ▸ (Nat.pow_le_pow_left h_le_hyp_3318 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have h_step_hyp_15824 : 3 * (Q : ℝ) ^ 100 ≤ B := by
    have : 3 * Q ^ 100 ≤ B := by
      rw [hB]
      calc 3 * Q ^ 100 ≤ 2 ^ 100 * Q ^ 100 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * Q) ^ 100 := (mul_pow 2 Q 100).symm
        _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * (logDef_62 F + finrankLogDef_16 F + coreArithmeticDef_722 F n) ≤ J := by
    rw [prop_fld_480]
    have ha₂ : a ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) haU 2
    have h₁ : 5 * a + 9 * a ^ 2 + coreArithmeticDef_722 F n ≤ (U : ℝ) ^ 3 := by linarith
    have h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + coreArithmeticDef_722 F n := by
      have := sq_nonneg a
      linarith
    exact matrix_linear_le_lem_2 (by positivity) hS₁ h₀ h₁ h_le_hyp_1918 h_step_hyp_15824 hD (h_le_hyp_8378.trans h_eq_hyp_322) hJs
  have h_log_hyp_142 : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * logDef_54 F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (zmod_eq_of_measurable_lem F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (zmod_eq_of_measurable_lem F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold logDef_54
    rw [hVr]
    exact inj_iff_lem hw hS₁ h_log_hyp_142 haU h_le_hyp_2134 h_step_hyp_62848 (h_le_hyp_986.trans h_eq_hyp_322) (by linarith) hB₁ hD hJs
  have h_le_hyp_14492 : zmod_eq_of_measurable_lem F ≤ U := by omega
  have IsPolyCoeffNatDegLePred6 : finrankLogDef_6 F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast h_subset_hyp_160
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast h_le_hyp_7266
    have h₃ : finrankLogDef_6 F = 100 * a ^ 2 := by
      rw [← h_step_hyp_7092]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have h_le_hyp_10736 : discrFinrankLogDef_4 F ≤ finrankLogDef_16 F := by
    rw [prop_fld_480, h_step_hyp_33764]
    have := sq_nonneg a
    linarith
  have h_step_hyp_33556 : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (coreArithmeticDef_1512 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast discr_log_abs_le_lem_54 h_le_hyp_9488 h_le_hyp_11888 hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨h_le_hyp_14782, hn, h_le_hyp_4534, h_le_hyp_2052, hUt⟩,
    ⟨by omega, hp₁, by omega, hj₁, core_arithmetic_le_lem_570 h_le_hyp_14782 hj₁⟩, h_card_hyp_132, ⟨h_le_hyp_14492, IsPolyCoeffNatDegLePred6⟩,
    ⟨hlift, h_eq_hyp_2056, h_le_hyp_10736, hsize⟩, ⟨h_step_hyp_33556, cardSumDef_10, h_le_hyp_13234⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
