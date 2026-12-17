module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191

private theorem aux_le_lem_2011 (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ finsetSumDef_6 n s := by
  unfold finsetSumDef_6
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem aux_lt_lem_1083 (hC : auxDef_9477) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * finsetSumDef_6 n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (h_step_25833 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * finsetSumDef_6 n s < 1 := by
  have h_step_18868 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h_step_6343 : 0 ≤ 1 / κ := (one_div_pos.mpr h_step_18868).le
  have hκs : 0 ≤ κ * s := mul_nonneg h_step_18868.le hs0
  have hI0 : 0 ≤ finsetSumDef_6 n (1 / κ) := aux_le_lem_2011 n h_step_6343 (by linarith)
  have hcvx : finsetSumDef_6 n ((κ * s) * (1 / κ)) ≤ (κ * s) * finsetSumDef_6 n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) h_step_6343 hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s h_step_18868.ne'
  rw [hss] at hcvx
  have h_step_4738 : (d : ℝ) * finsetSumDef_6 n s ≤ 1 - η := by
    calc (d : ℝ) * finsetSumDef_6 n s ≤ d * ((κ * s) * finsetSumDef_6 n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * finsetSumDef_6 n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have h_step_41235 : 0 < 4 / e := div_pos (by norm_num) he
  have h_step_51935 : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have h_step_23275 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n h_step_41235.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr h_step_25833.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * finsetSumDef_6 n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * finsetSumDef_6 n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left h_step_4738 h_step_51935.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt h_step_51935
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right h_step_23275 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem aux_lem_2779 : auxDef_3605 := by
  intro hC n d t hn hd κ hκ hβ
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
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_step_28038]; push_cast; ring
  have h_step_47426 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_step_2150
    linarith
  have h_step_51153 : (0 : ℝ) < (e : ℝ) + 4 := by linarith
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
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with h_step_5469
  have h_step_32329 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [h_step_5469, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_step_18868.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_step_51153.le) h_step_18868.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have h_step_36751 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [h_step_18296]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq h_step_51153.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_step_32329
  have aux_sym_2568 : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_step_36751 h_step_18868
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans aux_sym_2568 (mul_le_mul_of_nonneg_right h_step_30299 hx0)
  have h_step_49250 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with h_step_50861
  have h_step_41110 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_step_6384 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have aux_sym_9796 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with h_step_7405
  set t₀ : ℕ := N + 2 - 4 * n with h_step_22157
  have h_step_38248 : ν + 2 = N := by omega
  have h_step_11587 : t₀ + 4 * n = N + 2 := by omega
  have h_step_30644 : (ν : ℝ) + 2 = N := by exact_mod_cast h_step_38248
  have h_step_25782 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast h_step_11587
  have h_step_12062 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left h_step_41110 h_step_18868.le
  have h_step_27593 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right h_step_38926 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg h_step_25833.le h_step_51153.le]
  have h_step_16116 : 2 * N ≤ e + 4 := by exact_mod_cast h_step_27593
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
  have h_step_19185 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ h_step_47426]
    have h_step_52291 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * h_step_17522 + (1 / 4 : ℝ) * h_step_18296
    have h_step_15610 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [h_step_52291]
      linarith [mul_le_mul_of_nonneg_right (le_trans h_step_12081 h_step_15610) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this h_step_18868
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [h_step_30644, mul_div_assoc', div_le_iff₀ h_step_51153]
    linarith
  have h_step_40890 := aux_lt_lem_1083 hC (d := d) (by omega) h_step_38926 h_step_53948 h_step_47426 h_step_19185 h_step_25833
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, h_step_40890⟩
  · unfold auxDef_7718
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ auxDef_8466 n d t by omega)) h_step_54767,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), aux_sym_4352, h_step_45916, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have aux_sym_3898 : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left h_step_30299 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right aux_sym_1930 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold auxDef_13968
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end aux_sym_5167.AuxNs191
