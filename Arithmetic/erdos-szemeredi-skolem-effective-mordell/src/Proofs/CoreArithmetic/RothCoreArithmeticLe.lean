module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth

private theorem core_arithmetic_le_lem_1378 (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ sumDef_52 n s := by
  unfold sumDef_52
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem core_arithmetic_lt_lem_734 (hC : IsWittSubspaceLePred146) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * sumDef_52 n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (h_lt_hyp_1032 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * sumDef_52 n s < 1 := by
  have h_le_hyp_5262 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h_eq_hyp_1090 : 0 ≤ 1 / κ := (one_div_pos.mpr h_le_hyp_5262).le
  have hκs : 0 ≤ κ * s := mul_nonneg h_le_hyp_5262.le hs0
  have hI0 : 0 ≤ sumDef_52 n (1 / κ) := core_arithmetic_le_lem_1378 n h_eq_hyp_1090 (by linarith)
  have hcvx : sumDef_52 n ((κ * s) * (1 / κ)) ≤ (κ * s) * sumDef_52 n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) h_eq_hyp_1090 hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s h_le_hyp_5262.ne'
  rw [hss] at hcvx
  have h_step_hyp_5394 : (d : ℝ) * sumDef_52 n s ≤ 1 - η := by
    calc (d : ℝ) * sumDef_52 n s ≤ d * ((κ * s) * sumDef_52 n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * sumDef_52 n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have h_le_hyp_11482 : 0 < 4 / e := div_pos (by norm_num) he
  have h_ne_zero_hyp_1938 : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have h_exp_le_hyp_38 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n h_le_hyp_11482.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr h_lt_hyp_1032.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * sumDef_52 n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * sumDef_52 n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left h_step_hyp_5394 h_ne_zero_hyp_1938.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt h_ne_zero_hyp_1938
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right h_exp_le_hyp_38 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem core_arithmetic_eq_lem_2036 : IsMatrixLinearExistsPred150 := by
  intro hC n d t hn hd κ hκ hβ
  obtain ⟨h_step_hyp_44066, h_step_hyp_60974⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with h_step_hyp_31898
  set e : ℕ := polynomialRingsDef_1134 n d t with he
  set K : ℕ := polynomialRingsDef_482 n d t with hK
  set h : ℕ := polynomialRingsDef_310 n d t with hh
  set r : ℕ := polynomialRingsDef_418 n d t with hr
  set k : ℕ := polynomialRingsDef_190 n d t with hk
  have h_step_hyp_31790 : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have h_step_hyp_29054 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have h_step_hyp_49840 : h = polynomialRingsDef_1092 (2 * (n - 1)) e + K + 4 * n := rfl
  have h_step_hyp_29000 : polynomialRingsDef_770 n d t = 6 * h + e + 8 * (d + 2) := rfl
  have h_step_hyp_36850 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have h_step_hyp_9490 : k = (r ^ 2 + 1) * (polynomialRingsDef_770 n d t + (d + 2 * polynomialRingsDef_994 d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have h_le_hyp_15076 : (r ^ 2 + 1) * polynomialRingsDef_770 n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show polynomialRingsDef_770 n d t ≤ polynomialRingsDef_770 n d t + (d + 2 * polynomialRingsDef_994 d t + 2) ^ 8 + 1 by omega)
    omega
  have h_le_hyp_1012 : polynomialRingsDef_770 n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h_le_hyp_15076
  have norm_le_lem_480 : 2 ≤ r := by
    rw [h_step_hyp_36850]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have h_le_hyp_5512 : 64 * d ^ 2 ≤ e := by
    rw [h_step_hyp_31790]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have h_le_hyp_106 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have h_le_hyp_598 : 4 ≤ e := by omega
  have h_step_hyp_36490 : (2 * d) ^ 3 ≤ K := by
    have h_diff_on_diff_hyp_6 : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ h_diff_on_diff_hyp_6
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le h_le_hyp_5512)
      _ = K := h_step_hyp_29054.symm
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have core_arithmetic_eq_lem_1284 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := by rw [h_step_hyp_31898]; positivity
  have h_le_hyp_2972 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have core_arithmetic_le_lem_1142 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have core_arithmetic_exists_lem_828 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_le_hyp_5262 : 0 < κ := by linarith
  have h_le_hyp_8458 : κ + β ≤ d := by linarith
  have h_le_hyp_3310 : κ ≤ d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_step_hyp_31790]; push_cast; ring
  have h_lt_hyp_1968 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_le_hyp_598
    linarith
  have h_lt_hyp_2108 : (0 : ℝ) < (e : ℝ) + 4 := by linarith
  have h_le_hyp_5088 : β * e = 32 * n * d ^ 2 := by
    rw [heR, h_step_hyp_31898, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self core_arithmetic_eq_lem_1284.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [h_step_hyp_36850]; push_cast; ring
  have h_step_hyp_50636 : β * r = 2 * n * (d + 1) := by
    rw [hrR, h_step_hyp_31898, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self core_arithmetic_eq_lem_1284.ne', mul_one]
  set η : ℝ := β / (4 * κ) with h_step_hyp_62146
  have h_step_hyp_19794 : 4 * κ * η = β := by
    rw [h_step_hyp_62146, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) h_le_hyp_5262).ne'
  have h_lt_hyp_1032 : 0 < η := div_pos h_ne_zero_hyp_1696 (by linarith)
  have h_le_hyp_13510 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_step_hyp_44066 h_lt_hyp_1032.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg h_ne_zero_hyp_1696.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with h_step_hyp_6264
  have h_step_hyp_36628 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [h_step_hyp_6264, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_le_hyp_5262.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_lt_hyp_2108.le) h_le_hyp_5262.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have h_step_hyp_41654 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [h_le_hyp_5088]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq h_lt_hyp_2108.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_step_hyp_36628
  have val_fld_1424 : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_step_hyp_41654 h_le_hyp_5262
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans val_fld_1424 (mul_le_mul_of_nonneg_right h_le_hyp_8458 hx0)
  have h_step_hyp_55622 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with h_step_hyp_57466
  have h_abs_le_hyp_192 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_hyp_252 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have val_fld_5996 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with h_step_hyp_8420
  set t₀ : ℕ := N + 2 - 4 * n with h_step_hyp_25024
  have h_le_hyp_10708 : ν + 2 = N := by omega
  have h_step_hyp_13136 : t₀ + 4 * n = N + 2 := by omega
  have h_eq_zero_hyp_88 : (ν : ℝ) + 2 = N := by exact_mod_cast h_le_hyp_10708
  have h_eq_hyp_4480 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast h_step_hyp_13136
  have h_le_hyp_3298 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left h_abs_le_hyp_192 h_le_hyp_5262.le
  have h_le_hyp_7714 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right h_step_hyp_44066 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg h_lt_hyp_1032.le h_lt_hyp_2108.le]
  have h_step_hyp_18246 : 2 * N ≤ e + 4 := by exact_mod_cast h_le_hyp_7714
  have h_step_hyp_36064 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d h_step_hyp_36064
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := h_step_hyp_29054.symm
  have h_le_hyp_2760 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  have h_eq_hyp_7502 : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ h_lt_hyp_660]
    linarith
  have h_step_hyp_21680 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ h_lt_hyp_1968]
    have h_step_hyp_59092 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * h_step_hyp_19794 + (1 / 4 : ℝ) * h_le_hyp_5088
    have h_le_hyp_4264 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [h_step_hyp_59092]
      linarith [mul_le_mul_of_nonneg_right (le_trans h_le_hyp_3310 h_le_hyp_4264) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this h_le_hyp_5262
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [h_eq_zero_hyp_88, mul_div_assoc', div_le_iff₀ h_lt_hyp_2108]
    linarith
  have h_card_hyp_132 := core_arithmetic_lt_lem_734 hC (d := d) (by omega) h_step_hyp_44066 h_step_hyp_60974 h_lt_hyp_1968 h_step_hyp_21680 h_lt_hyp_1032
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, h_card_hyp_132⟩
  · unfold IsPolynomialRingsLePred118
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ polynomialRingsDef_770 n d t by omega)) h_le_hyp_15076,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), norm_le_lem_480, h_ne_zero_hyp_1696, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have val_fld_2332 : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left h_le_hyp_8458 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right core_arithmetic_le_lem_1142 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold IsWittSubspaceLePred210
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end Arithmetic2.Roth
