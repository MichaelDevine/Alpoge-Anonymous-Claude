module
public import Proofs.General.LogSqrtNnreal3
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

theorem aux_le_lem_7592 {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem aux_le_lem_5081 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun aux_sym_4323 h_step_19795 B => ?_⟩
  by_cases aux_sym_4395 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.fld_2641 aux_sym_4395⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (aux_sym_10046 C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := log_le_lem_563 K ϑ aux_sym_4395
  refine ⟨x₀, fun x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨h_step_16383, h_step_2991, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have h_step_8919 : (0 : ℝ) ≤ aux_sym_10046 C := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have aux_sym_2961 : 1 ≤ Real.log x := le_trans hK1 h_step_2991
  have hx1 : 1 ≤ x := h0.fld_157
  have h_step_33788 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ aux_sym_2961 (by norm_num)
  have h_step_27671 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ aux_sym_2961 (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans h_step_16383 h0.fld_2754
  have h_step_5703 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left h_step_33788 (by linarith)) hn_ge
  have h_step_25287 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have aux_sym_9572 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.aux_sym_5686
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hW.fld_2143
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_17128 : 1 ≤ h * T := by nlinarith
  have h_step_35652 : 0 < h * T := by linarith
  have h_step_17450 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_step_17128
  have h_step_10141 : Real.log T ≤ Real.log (h * T) := Real.log_le_log aux_sym_4786 (by nlinarith)
  have h_step_49145 : (c : ℝ) + 10 ≤ aux_sym_4323 := by exact_mod_cast h_step_19795
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (aux_sym_4323 : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.log_fld_17
  have h_step_12468 : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have h_step_11388 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_42554 : (10 : ℝ) * Real.log (h * T) ≤ aux_sym_4323 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_17450
  have hcc : (c : ℝ) * Real.log (h * T) ≤ aux_sym_4323 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_17450
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have h_step_53901 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos aux_sym_4786 _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_step_8279 : 3 ≤ aux_sym_10046 C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have h_step_21406 : (aux_sym_10046 C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at h_step_2991; linarith
  have h_step_38824 : ((aux_sym_10046 C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right h_step_21406 aux_sym_1930
    have hs := h0.log_fld_29
    linarith
  have h_step_13302 : aux_sym_10046 C * n + 6 * n ≤ side := by
    have : ((aux_sym_10046 C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ aux_sym_10046 C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + aux_sym_10046 C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.fld_444
    have h3 := hw.fld_2354
    have h4 := hw.fld_1058
    have h5 := hw.fld_728
    generalize aux_sym_10046 C * n = p at h2 h_step_13302 hnp ⊢
    omega
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, aux_sym_9378, aux_sym_7587⟩ := key
  have h_step_32022 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have h_step_21241 : ((e₃ + 6 * n + aux_sym_10046 C * n : ℕ) : ℝ) = side := by rw [aux_sym_7587]
    push_cast at h_step_21241
    have hs := h0.log_fld_29
    linarith
  have h_step_40752 : 1 ≤ Y := hW.fld_19
  have h_step_33655 : 0 < Y := by linarith
  have h_step_16421 : 0 ≤ Real.log Y := Real.log_nonneg h_step_40752
  have h_step_5984 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_fld_51 h_step_12468
  have aux_sym_10106 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos h_step_33655 _) (pow_pos h_step_35652 _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos h_step_33655 _).ne' (pow_pos h_step_35652 _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at h_step_2991; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have h_step_42827 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have h_step_54222 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have aux_sym_6438 : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right h_step_54222 aux_sym_1930
    have aux_sym_6135 : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left h_step_11388.le he0
    have aux_sym_1912 : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 h_step_42827
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left h_step_5984 (by linarith)
    linarith
  have h_step_256 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ aux_sym_10106
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_40752 (by omega)) (pow_nonneg h_step_35652.le _)
  exact ⟨aux_le_lem_7592 aux_sym_5336 h_step_53901, aux_le_lem_7592 aux_sym_5555 h_step_53901, aux_le_lem_7592 aux_sym_3657 h_step_53901,
    aux_le_lem_7592 aux_sym_9236 h_step_53901, aux_le_lem_7592 aux_sym_4183 h_step_53901, aux_sym_10106, aux_sym_7150,
    aux_le_lem_7592 aux_sym_9378 h_step_53901, h_step_256⟩

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
