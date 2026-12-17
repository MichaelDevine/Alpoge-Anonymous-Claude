module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191


private theorem aux_le_lem_3473 {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (h_step_38926 : 2 ≤ κ)
    (h_step_53948 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have h_step_18868 : 0 < κ := by linarith
  have aux_sym_6589 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with h_step_39045
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [h_step_39045]
    field_simp
    ring
  have aux_sym_4153 : a ≤ 1 := by
    rw [h_step_39045, div_le_one aux_sym_6589]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have aux_sym_5406 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [aux_sym_5406, mul_div_assoc', div_le_one (by positivity)]
    exact h_step_53948
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have h_step_48118 : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [h_step_39045]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna aux_sym_6589.le]

private theorem aux_lt_lem_970 {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (h_step_38926 : 2 ≤ κ)
    (h_step_28694 : κ < d) (h_step_53948 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (h_step_1947 : κ * ν ≤ (1 - η) * e) (h_step_19185 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have h_step_18868 : 0 < κ := by linarith
  have aux_sym_1930 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := aux_le_lem_3473 hd h_step_38926 h_step_53948
  set lam : ℝ := κ - 2 with aux_sym_6910
  have h_step_41741 : 0 ≤ lam := by linarith
  have h_step_25968 : 0 < lam := by
    rcases h_step_41741.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have h_step_32201 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have aux_sym_8385 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left h_step_1947 h_step_41741
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← h_step_19185]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 h_step_18868.le
    have h4 : 2 + lam = κ := by rw [aux_sym_6910]; ring
    rw [h4]
    nlinarith
  have h_step_37854 : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have h_step_49918 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ aux_sym_8385 h_step_37854 two_ne_zero
  have aux_sym_5406 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ h_step_49918 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [aux_sym_6910]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at aux_sym_5406
  have aux_sym_6653 : 0 < d := by linarith
  have h_step_47005 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have h_step_7688 : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left aux_sym_5406 aux_sym_6653
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right h_step_53948 hB
  exact lt_of_mul_lt_mul_left h_step_7688 h_step_47005.le

theorem aux_lem_19924 : auxDef_4452 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨h_step_38926, h_step_53948⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with h_step_28129
  set e : ℕ := auxDef_12719 n d t with he
  set K : ℕ := auxDef_5366 n d t with hK
  set h : ℕ := aux_sym_2643 n d t with hh
  set r : ℕ := auxDef_4531 n d t with hr
  set k : ℕ := auxDef_1964 n d t with hk
  have h_step_28038 : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have h_step_25682 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have h_step_44111 : h = aux_decl_936 (2 * (n - 1)) e + K + 4 * n := rfl
  have h_step_25636 : auxDef_8466 n d t = 6 * h + e + 8 * (d + 2) := rfl
  have h_step_32527 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have h_step_8336 : k = (r ^ 2 + 1) * (auxDef_8466 n d t + (d + 2 * auxDef_11119 d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have h_step_54767 : (r ^ 2 + 1) * auxDef_8466 n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show auxDef_8466 n d t ≤ auxDef_8466 n d t + (d + 2 * auxDef_11119 d t + 2) ^ 8 + 1 by omega)
    omega
  have h_step_3631 : auxDef_8466 n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h_step_54767
  have aux_sym_4352 : 2 ≤ r := by
    rw [h_step_32527]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have h_step_19849 : 64 * d ^ 2 ≤ e := by
    rw [h_step_28038]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have h_step_462 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have h_step_2150 : 4 ≤ e := by omega
  have h_step_32201 : (2 * d) ^ 3 ≤ K := by
    have h_step_12493 : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ h_step_12493
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le h_step_19849)
      _ = K := h_step_25682.symm
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have aux_sym_799 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h_step_45916 : 0 < β := by rw [h_step_28129]; positivity
  have h_step_10953 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have aux_sym_1930 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_6653 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_18868 : 0 < κ := by linarith
  have h_step_30299 : κ + β ≤ d := by linarith
  have h_step_12081 : κ ≤ d := by linarith
  have h_step_28694 : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_step_28038]; push_cast; ring
  have h_step_47426 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_step_2150
    linarith
  have h_step_18296 : β * e = 32 * n * d ^ 2 := by
    rw [heR, h_step_28129, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self aux_sym_799.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [h_step_32527]; push_cast; ring
  have h_step_44835 : β * r = 2 * n * (d + 1) := by
    rw [hrR, h_step_28129, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self aux_sym_799.ne', mul_one]
  set η : ℝ := β / (4 * κ) with h_step_55017
  have h_step_17522 : 4 * κ * η = β := by
    rw [h_step_55017, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) h_step_18868).ne'
  have h_step_25833 : 0 < η := div_pos h_step_45916 (by linarith)
  have h_step_48699 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_step_38926 h_step_25833.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg h_step_45916.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with h_step_5469
  have h_step_32329 : κ * x = (1 - η) * (e : ℝ) := by
    rw [h_step_5469, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_step_18868.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_step_47426.le) h_step_18868.le
  have h_step_36751 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right h_step_12081 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [h_step_18296]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq h_step_47426.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_step_32329
  have aux_sym_2568 : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_step_36751 h_step_18868
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans aux_sym_2568 (mul_le_mul_of_nonneg_right h_step_30299 hx0)
  have h_step_49250 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with h_step_7405
  have h_step_54919 : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have h_step_49240 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have h_step_39892 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with h_step_22157
  have h_step_11587 : t₀ + 4 * n = ν + 4 := by omega
  have h_step_25782 : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast h_step_11587
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left h_step_54919 h_step_18868.le
  have h_step_29561 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right h_step_38926 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg h_step_25833.le h_step_47426.le]
  have h_step_53279 : 2 * ν ≤ e := by exact_mod_cast h_step_29561
  have h_step_31810 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d h_step_31810
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := h_step_25682.symm
  have h_step_10197 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have h_step_17142 : (0 : ℝ) < k := by linarith
  have h_step_43002 : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ h_step_17142]
    linarith
  have h_step_19185 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h_step_17522 + (1 / 4 : ℝ) * h_step_18296
  have h_step_40890 := aux_lt_lem_970 (n := n) (d := (d : ℝ)) (by omega) aux_sym_6653 h_step_38926 h_step_28694 h_step_53948 h_step_47426
    (Nat.cast_nonneg ν) (by linarith) h_step_19185
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, h_step_40890⟩
  · unfold auxDef_7718
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ auxDef_8466 n d t by omega)) h_step_54767,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), aux_sym_4352, h_step_45916, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have aux_sym_3898 : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right h_step_30299 (by linarith)
      linarith [mul_le_mul_of_nonneg_right aux_sym_1930 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold auxDef_13968
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end aux_sym_5167.AuxNs191
