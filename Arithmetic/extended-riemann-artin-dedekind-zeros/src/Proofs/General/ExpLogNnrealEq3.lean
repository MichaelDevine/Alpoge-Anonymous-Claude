module
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853.ExpLogNs10

theorem exp_log_eq_lem_10 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem aux_le_lem_286 (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem exp_le_lem_70 {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem exp_le_of_log_lem {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem aux_sym_6187 {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853.ExpLogNs10

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

set_option maxHeartbeats 800000 in
open ExpLogNs10 in
theorem log_le_lem_713 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun aux_sym_4323 h_step_19795 B => ?_⟩
  by_cases aux_sym_4395 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.fld_2641 aux_sym_4395⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := log_le_lem_563 (D + 2 * K' + 4) ϑ aux_sym_4395
  obtain ⟨x₃, hx₃⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨aux_sym_4302, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, h_step_27763, h_step_8279, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 W
  have hx1 : 1 ≤ x := h0.fld_157
  have hx0 : 0 < x := by linarith
  have aux_sym_9197 : 1 ≤ C := h0.fld_1604
  have hA₁ : 20 ≤ A₁ := h0.fld_131
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h_step_46971 : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have aux_sym_2961 : 1 ≤ Real.log x := by linarith
  have h_step_17229 : 0 < Real.log x := by linarith
  have h_step_11388 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_step_33162 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_step_40413 : 0 < Real.log 2 := by linarith
  have h_step_24554 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 aux_sym_4395.le
  have hn : x ^ ϑ ≤ n := h0.fld_2754
  have hn1 : (1 : ℝ) ≤ n := h_step_24554.trans hn
  have h_step_21385 : K' * Real.log x ≤ n * Real.log 2 := by
    have h_step_33788 : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ aux_sym_2961 (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left h_step_33788 (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h_step_40752 : 1 ≤ Y := hW.fld_19
  have h_step_33655 : 0 < Y := by linarith
  have aux_sym_9572 : 1 ≤ T := (one_le_pow₀ hx1).trans hW.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hW.fld_2143
  have h_step_17128 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_39010 : 0 ≤ Real.log Y := Real.log_nonneg h_step_40752
  have h_step_8188 : Real.log Y ≤ B * Real.log x := hW.log_fld_51
  have h_step_12468 : 0 ≤ B * Real.log x := h_step_39010.trans h_step_8188
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right h_step_17229).mp h_step_12468
  have h_step_17544 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_step_17128
  have h_step_49145 : (1 : ℝ) ≤ aux_sym_4323 := by exact_mod_cast h_step_19795
  have h_step_26010 : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.log_fld_17
    have h2 : 1 * Real.log (h * T) ≤ aux_sym_4323 * Real.log (h * T) := mul_le_mul_of_nonneg_right h_step_49145 h_step_17544
    linarith
  have h_step_8625 : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg h_step_23650
    linarith
  have h_step_20093 : Y ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem h_step_33655 h_step_8188
  have h_step_29726 : h * T ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem (by linarith) h_step_26010
  have h_step_39840 : T ≤ Real.exp (B * Real.log x) := exp_le_of_log_lem aux_sym_4786 h_step_8625
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have h_step_2908 : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) h_step_12468
  have h_step_18256 : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_step_17229.le
  have h_step_29912 : (aux_sym_10046 C : ℝ) * n + 7 * n ≤ side := by
    have := h_step_8279
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have h_step_8257 : aux_sym_10046 C * n + 7 * n ≤ side := by
    have : ((aux_sym_10046 C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = aux_sym_10046 C * n := ⟨_, rfl⟩
  rw [← hP] at h_step_8257
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.fld_444, ← hP]; omega
  have h_step_22478 : e₁ ≤ side := by omega
  have h_step_20322 : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have h_step_31170 : (e₁ : ℝ) + aux_sym_10046 C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have h_step_38712 : (side : ℝ) / 2 ≤ e₁ := by
    have := h_step_8279
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have h_step_9623 : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.log_fld_29
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg aux_sym_9197)]
      exact le_mul_of_one_le_right (Real.log_nonneg aux_sym_9197) aux_sym_2961
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_17229.le
    have aux_sym_7858 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_17229.le
    have aux_sym_755 : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left aux_sym_7858 (by positivity)
    have aux_sym_6595 : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have h_step_40142 : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have h_step_42062 : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul h_step_42062 h_step_42062 (by linarith) (by linarith)
    have aux_sym_7635 : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq h_step_40413.le
    have aux_sym_4725 : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h_step_11388.le (by positivity)
    have aux_sym_5959 : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have h_step_10364 : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right h_step_40142 h_step_17229.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have h_step_30259 : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 h_step_2908
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left h_step_10364 (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right h_step_9623 h_step_40413.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_40413.le
    linarith
  have h_step_24238 : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg aux_sym_9197) (mul_nonneg (by linarith) h_step_17229.le))
  have h_step_55950 : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) h_step_12468
  have h_step_28053 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [exp_log_eq_lem_10]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (exp_le_lem_70 h_step_33655.le h_step_20093 _) (exp_le_lem_70 (by linarith) h_step_29726 _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have h_step_54370 : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le aux_sym_9197 this
  have h_step_33534 : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← h_step_33534, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := h_step_27763
  have h_step_42534 : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [h_step_54370, exp_log_eq_lem_10]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (exp_le_lem_70 (by linarith) hwe _) (exp_le_lem_70 aux_sym_4786.le h_step_39840 _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have h_step_53901 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [exp_log_eq_lem_10]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := exp_le_lem_70 aux_sym_4786.le h_step_39840 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have aux_sym_10106 : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (aux_le_lem_286 r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) h_step_42534
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have h_step_21196 : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ aux_sym_9197 hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) h_step_21196 n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.fld_690, aux_sym_10288]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have h_step_47541 : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast h_step_42534
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have h_step_39531 : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log h_step_47541 hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have h_step_41736 : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have aux_sym_8200 : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right h_step_41736 (by linarith)
      rw [exp_log_eq_lem_10, Real.rpow_def_of_pos h_step_47541]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right h_step_39531 (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [exp_log_eq_lem_10]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := exp_le_lem_70 aux_sym_4786.le h_step_39840 _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have aux_sym_10106 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, aux_sym_10046, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h_step_16568 : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have h_step_55077 : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast h_step_20322
    linarith
  have h_step_42778 : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.fld_1681
  have h_step_21851 : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply aux_sym_6187 (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right h_step_16568.le (by linarith)
    linarith
  have h_step_29774 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply aux_sym_6187 (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right h_step_55077.le (by linarith)
    linarith
  refine ⟨h_step_28053.trans (pow_le_pow_right₀ (by norm_num) h_step_22478), h_step_21851, by omega, h4,
    h_step_28053.trans (pow_le_pow_right₀ (by norm_num) h_step_20322), aux_sym_10106, h7, ?_, h_step_29774⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_40752 (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := h_step_28053

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
