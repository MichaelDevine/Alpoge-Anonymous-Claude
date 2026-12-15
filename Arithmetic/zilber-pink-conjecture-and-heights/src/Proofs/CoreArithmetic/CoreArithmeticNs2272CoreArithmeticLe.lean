module
public import Mathlib
public import Proofs.CoreArithmetic.CoreArithmeticNs538MonoLe80

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs2272

theorem core_arithmetic_le_lem_4966 {T : ℝ} (val_fld_5822 : 1 ≤ T) {h_step_hyp_61940 matrixLinearDef_724 h_step_hyp_54494 : ℕ} (hd : 1 ≤ matrixLinearDef_724) (h : h_step_hyp_61940 * (3 * matrixLinearDef_724) ≤ h_step_hyp_54494) :
    T ^ (-((h_step_hyp_54494 : ℝ) / (3 * (matrixLinearDef_724 : ℝ)))) ≤ (T ^ h_step_hyp_61940)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
  have h_finrank_le_hyp_132 : (1 : ℝ) ≤ matrixLinearDef_724 := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((h_step_hyp_61940 * (3 * matrixLinearDef_724) : ℕ) : ℝ) ≤ (h_step_hyp_54494 : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem artin_galois_le_lem_1582 {T C Y Λ : ℝ} {a z A : ℕ} (val_fld_5822 : 1 ≤ T) (val_fld_5594 : 0 < C) (h_step_hyp_23234 : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have val_fld_2864 : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos val_fld_2864 z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ val_fld_5822 hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_step_hyp_23234 (pow_pos val_fld_2864 a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ val_fld_5594]; linarith
  exact h4.trans hΛ

theorem exp_le_lem_584 {T Y N : ℝ} {W m : ℕ} (val_fld_5822 : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have h_le_hyp_8164 : 1 ≤ T ^ W := one_le_pow₀ val_fld_5822
  have h_le_hyp_2530 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have h_eq_hyp_6070 : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ h_le_hyp_2530 (by omega)) hV hV0 (by positivity)) hN
  refine ⟨h_eq_hyp_6070, fun V hV0 hV => h_eq_hyp_6070 V hV0 (hV.trans (le_self_pow₀ h_le_hyp_8164 (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ h_le_hyp_2530 (by omega)) (hV.trans (le_self_pow₀ h_le_hyp_8164 (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

theorem log_le_lem_848 {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (abs_sum_le_lem_246 : 0 < v) (core_arithmetic_eq_lem_15176 : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (val_fld_2864 : 0 < T)
    (h_dvd_hyp_98 : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) abs_sum_le_lem_246
  have h_eq_hyp_8048 : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have h_le_hyp_4620 : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero h_eq_hyp_8048 (pow_pos val_fld_2864 _).ne') hrp.ne', Real.log_mul h_eq_hyp_8048 (pow_pos val_fld_2864 _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have diff_on_diff_exists_lem_8 := (Real.log_le_log hpos hle).trans_eq hR
  have h_step_hyp_7750 : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans h_dvd_hyp_98
  have h_card_hyp_30 : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem log_le_lem_280 {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (IsConvexMeasureExistsPred82 : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (h_log_hyp_134 : Real.log (4 * Z) ≤ ℓ) (h_log_le_hyp_658 : Real.log X ≤ (2 * m + 2) * ℓ)
    (h_le_hyp_10578 : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) IsConvexMeasureExistsPred82).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

theorem core_arithmetic_le_lem_4394 {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (polynomial_rings_eq_lem_774 : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) polynomial_rings_eq_lem_774
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

theorem core_arithmetic_le_of_log_lem_28 {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (polynomial_rings_eq_lem_1442 : 0 < q) (hq : q ≤ m ^ (2 * B))
    (val_fld_5822 : m ^ (c + 2 * B + 3) ≤ T) (val_fld_6406 : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos polynomial_rings_eq_lem_1442]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem core_arithmetic_le_lem_1938 {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem core_arithmetic_le_lem_5380 {m ℓ : ℝ} (h_step_hyp_7750 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ h_step_hyp_7750 hℓ 2
  nlinarith

theorem core_arithmetic_le_lem_2034 {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (IsConvexMeasureExistsPred82 : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [core_arithmetic_le_lem_1938 hm]

theorem abelian_heights_le_lem_48 {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (h_step_hyp_4904 : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

theorem log_mono_exists_lem {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (val_fld_5822 : 1 ≤ T) (polynomial_rings_eq_lem_774 : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (h_dvd_hyp_98 : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (sumDef_204 : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, sumDef_204 n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < sumDef_204 n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ sumDef_204 n) ∧ ∀ n : ℕ, (sumDef_204 n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have val_fld_2864 : 0 < T := by linarith
  have polynomial_rings_eq_lem_1442 : 0 < q := by linarith
  obtain ⟨e, h_step_hyp_37118, he⟩ := CoreArithmeticNs538.mono_le_lem_80 (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822) (Real.one_le_rpow polynomial_rings_eq_lem_774 (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le polynomial_rings_eq_lem_774 (by gcongr))
      (pow_pos val_fld_2864 a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos val_fld_2864 a)).ne'
  have h_le_hyp_9520 : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos val_fld_2864 a).le; linarith [one_le_pow₀ (n := a) val_fld_5822]
  have h_le_hyp_15300 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, h_step_hyp_37118, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := log_le_lem_848 h_le_hyp_15300 (by exact_mod_cast hv1) h_le_hyp_9520 (he n).2 polynomial_rings_eq_lem_1442 val_fld_2864 h_dvd_hyp_98 hT
  rw [div_mul_eq_mul_div] at h
  exact h

theorem core_arithmetic_le_lem_3436 {T Y h_step_hyp_44098 : ℝ} {W coreArithmeticDef_2398 : ℕ} (hT : 2 ≤ T) (h_le_hyp_11368 : 1 ≤ Y) (hY : Y ≤ T ^ h_step_hyp_44098)
    (hBt : h_step_hyp_44098 ≤ coreArithmeticDef_2398) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (coreArithmeticDef_2398 + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_eq_hyp_5894 : 1 ≤ T ^ W := one_le_pow₀ val_fld_5822
  have h_step_hyp_56102 : Y ≤ T ^ coreArithmeticDef_2398 := by
    have h := Real.rpow_le_rpow_of_exponent_le val_fld_5822 hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) h_eq_hyp_5894⟩
  calc 2 * Y * T ^ W ≤ T * T ^ coreArithmeticDef_2398 * T ^ W := by gcongr
    _ = T ^ (coreArithmeticDef_2398 + 1 + W) := by ring

theorem core_arithmetic_le_lem_5418 {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

theorem log_le_lem_1502 {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (IsConvexMeasureExistsPred82 : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (h_mem_hyp_158 : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (h_log_le_hyp_658 : Real.log X ≤ (2 * m + 2) * ℓ) (h_log_lt_hyp_62 : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (h_le_hyp_10578 : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) h_mem_hyp_158).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) h_log_lt_hyp_62) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact log_le_lem_280 hN hA IsConvexMeasureExistsPred82 hX hNX h2 h_log_le_hyp_658 (by linarith) hℓ hm

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs2272
