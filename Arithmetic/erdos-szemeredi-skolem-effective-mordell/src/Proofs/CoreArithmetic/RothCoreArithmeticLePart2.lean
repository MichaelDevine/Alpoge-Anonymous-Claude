module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth


private theorem core_arithmetic_le_lem_2294 {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (h_step_hyp_44066 : 2 ≤ κ)
    (h_step_hyp_60974 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have h_le_hyp_5262 : 0 < κ := by linarith
  have core_arithmetic_eq_lem_15176 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with h_step_hyp_44200
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [h_step_hyp_44200]
    field_simp
    ring
  have polynomial_rings_lt_lem_106 : a ≤ 1 := by
    rw [h_step_hyp_44200, div_le_one core_arithmetic_eq_lem_15176]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have deriv_coeff_nat_deg_le_lem_6 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [deriv_coeff_nat_deg_le_lem_6, mul_div_assoc', div_le_one (by positivity)]
    exact h_step_hyp_60974
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have h_mem_hyp_3758 : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [h_step_hyp_44200]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna core_arithmetic_eq_lem_15176.le]

private theorem core_arithmetic_lt_lem_664 {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (h_step_hyp_44066 : 2 ≤ κ)
    (h_lt_hyp_1164 : κ < d) (h_step_hyp_60974 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (h_le_hyp_538 : κ * ν ≤ (1 - η) * e) (h_step_hyp_21680 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have h_le_hyp_5262 : 0 < κ := by linarith
  have core_arithmetic_le_lem_1142 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := core_arithmetic_le_lem_2294 hd h_step_hyp_44066 h_step_hyp_60974
  set lam : ℝ := κ - 2 with val_fld_4140
  have h_le_hyp_11608 : 0 ≤ lam := by linarith
  have h_lt_hyp_1044 : 0 < lam := by
    rcases h_le_hyp_11608.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have h_step_hyp_36490 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have matrixLinearDef_1242 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_538 h_le_hyp_11608
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← h_step_hyp_21680]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 h_le_hyp_5262.le
    have h4 : 2 + lam = κ := by rw [val_fld_4140]; ring
    rw [h4]
    nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have h_step_hyp_56404 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ matrixLinearDef_1242 h_ne_zero_hyp_1368 two_ne_zero
  have deriv_coeff_nat_deg_le_lem_6 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ h_step_hyp_56404 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [val_fld_4140]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at deriv_coeff_nat_deg_le_lem_6
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have h_lt_hyp_1948 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have h_eq_hyp_1326 : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left deriv_coeff_nat_deg_le_lem_6 core_arithmetic_exists_lem_828
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right h_step_hyp_60974 hB
  exact lt_of_mul_lt_mul_left h_eq_hyp_1326 h_lt_hyp_1948.le

theorem core_arithmetic_eq_lem_15430 : IsMatrixLinearExistsPred188 := by
  intro n d t hn hd κ hκ hβ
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
  have h_lt_hyp_1164 : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_step_hyp_31790]; push_cast; ring
  have h_lt_hyp_1968 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_le_hyp_598
    linarith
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
  set x : ℝ := (1 - η) * (e : ℝ) / κ with h_step_hyp_6264
  have h_step_hyp_36628 : κ * x = (1 - η) * (e : ℝ) := by
    rw [h_step_hyp_6264, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_le_hyp_5262.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_lt_hyp_1968.le) h_le_hyp_5262.le
  have h_step_hyp_41654 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right h_le_hyp_3310 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [h_le_hyp_5088]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq h_lt_hyp_1968.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_step_hyp_36628
  have val_fld_1424 : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_step_hyp_41654 h_le_hyp_5262
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans val_fld_1424 (mul_le_mul_of_nonneg_right h_le_hyp_8458 hx0)
  have h_step_hyp_55622 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with h_step_hyp_8420
  have h_eq_hyp_9616 : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_hyp_2046 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have h_step_hyp_45176 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with h_step_hyp_25024
  have h_step_hyp_13136 : t₀ + 4 * n = ν + 4 := by omega
  have h_eq_hyp_4480 : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast h_step_hyp_13136
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left h_eq_hyp_9616 h_le_hyp_5262.le
  have h_le_hyp_8230 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right h_step_hyp_44066 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg h_lt_hyp_1032.le h_lt_hyp_1968.le]
  have h_le_hyp_14708 : 2 * ν ≤ e := by exact_mod_cast h_le_hyp_8230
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
  have h_step_hyp_21680 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h_step_hyp_19794 + (1 / 4 : ℝ) * h_le_hyp_5088
  have h_card_hyp_132 := core_arithmetic_lt_lem_664 (n := n) (d := (d : ℝ)) (by omega) core_arithmetic_exists_lem_828 h_step_hyp_44066 h_lt_hyp_1164 h_step_hyp_60974 h_lt_hyp_1968
    (Nat.cast_nonneg ν) (by linarith) h_step_hyp_21680
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, h_card_hyp_132⟩
  · unfold IsPolynomialRingsLePred118
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ polynomialRingsDef_770 n d t by omega)) h_le_hyp_15076,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), norm_le_lem_480, h_ne_zero_hyp_1696, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have val_fld_2332 : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right h_le_hyp_8458 (by linarith)
      linarith [mul_le_mul_of_nonneg_right core_arithmetic_le_lem_1142 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold IsWittSubspaceLePred210
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end Arithmetic2.Roth
