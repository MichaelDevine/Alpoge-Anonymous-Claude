module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs4700.LogNs7

theorem aux_le_lem_5235 {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem log_le_lem_65 {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem aux_le_lem_3778 {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le h_step_36657; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add h_step_23845, Real.rpow_one, Real.rpow_neg h_step_23845.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos h_step_23845 _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ h_step_23845 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos h_step_23845 _) (by rw [← e1]; exact hA.trans hp)

theorem aux_le_lem_3981 {aux_sym_8690 : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (h_step_31245 : (aux_sym_8690 : ℝ) ≤ Θ) :
    (aux_sym_8690 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have h_step_23845 : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub h_step_23845, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_step_23845 _
  have h_step_40367 : (aux_sym_8690 : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) aux_sym_8690]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h_step_40367 hpos.le]

theorem log_le_lem_419 {AuxStruct76 n κ aux_sym_7106 : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (h_step_35439 : (AuxStruct76 : ℝ) ≤ Θ) (h_step_4250 : (n : ℝ) ≤ Θ)
    (h_step_14765 : (κ : ℝ) ≤ Θ) (h_step_4700 : 1 ≤ (κ : ℝ) * n) (aux_sym_3331 : 1 ≤ (aux_sym_7106 : ℝ)) (h_step_33088 : Real.log aux_sym_7106 ≤ Θ)
    (h_step_47700 : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (AuxStruct76 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n))) ∧
      (AuxStruct76 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n))) ≤ h * T / 4 := by
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_19308 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_step_4700
  have h_step_13874 : 0 ≤ Real.log (aux_sym_7106 : ℝ) := Real.log_nonneg aux_sym_3331
  have h_step_33675 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul h_step_14765 h_step_4250 (by positivity) (by linarith)
    nlinarith
  have h_step_14704 : 0 ≤ Real.log (aux_sym_7106 : ℝ) + (AuxStruct76 : ℝ) * n + AuxStruct76 * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg h_step_13874 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_step_19308)
  have hL : Real.log (aux_sym_7106 : ℝ) + (AuxStruct76 : ℝ) * n + AuxStruct76 * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (AuxStruct76 : ℝ) * n ≤ Θ * Θ := mul_le_mul h_step_35439 h_step_4250 (by positivity) (by linarith)
    have a2 : (AuxStruct76 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul h_step_35439 h_step_33675 h_step_19308 (by linarith)
    have aux_sym_8407 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have aux_sym_6691 : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) h_step_14704), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (AuxStruct76 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have h_step_23845 : 0 ≤ Θ := by linarith
    have aux_sym_8602 : 0 ≤ h := le_trans h_step_47700 hϖ
    gcongr
  have h_step_43846 : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have h_step_42554 : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_step_43846 (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have aux_sym_7858 : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have aux_sym_755 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem log_le_lem_700 {AuxStruct76 n κ aux_sym_7106 : ℕ} {ϖ h aux_sym_4159 t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (aux_sym_3331 : 1 ≤ (aux_sym_7106 : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (h_step_31931 : t₄ * 100 ≤ h) (h_step_29593 : (AuxStruct76 : ℝ) * (AuxStruct76 + 1) + 1 ≤ aux_sym_4159) :
    5 * ((5 * (n : ℝ))⁻¹ * ((AuxStruct76 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ aux_sym_4159 * h * (κ * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log (κ * n)) := by
  have aux_sym_1930 : (n : ℝ) ≠ 0 := by linarith
  have h_step_4700 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_step_19308 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_step_4700
  have h_step_13874 : 0 ≤ Real.log (aux_sym_7106 : ℝ) := Real.log_nonneg aux_sym_3331
  have hB1 : 1 ≤ Real.log (aux_sym_7106 : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have h_step_50885 : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have h_step_8187 : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log aux_sym_7106 + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_50885 hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have h_step_35345 : h ≤ P := by
    have := mul_le_mul_of_nonneg_left h_step_8187 (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have h_step_27821 : Real.log (aux_sym_7106 : ℝ) + AuxStruct76 * n + AuxStruct76 * Real.log ((κ : ℝ) * n)
      ≤ (AuxStruct76 + 1) * (Real.log aux_sym_7106 + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) AuxStruct76) h_step_13874]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((AuxStruct76 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (AuxStruct76 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (AuxStruct76 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log aux_sym_7106 + AuxStruct76 * n + AuxStruct76 * Real.log (κ * n)))
      ≤ AuxStruct76 * (AuxStruct76 + 1) * P := by
    have h_step_14704 : 0 ≤ Real.log (aux_sym_7106 : ℝ) + (AuxStruct76 : ℝ) * n + AuxStruct76 * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg h_step_13874 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_step_19308)
    calc _ ≤ (AuxStruct76 : ℝ) * h * n * (κ * (n + 1) * ((AuxStruct76 + 1) * (Real.log aux_sym_7106 + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have h_step_50328 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have aux_sym_7858 : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ h_step_50328
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ AuxStruct76 * (AuxStruct76 + 1) * P + P := add_le_add e2 aux_sym_7858
    _ = ((AuxStruct76 : ℝ) * (AuxStruct76 + 1) + 1) * P := by ring
    _ ≤ aux_sym_4159 * P := mul_le_mul_of_nonneg_right h_step_29593 hP0
    _ = _ := by rw [hP]; ring

theorem log_le_lem_613 {aux_sym_9258 n κ aux_sym_7106 : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (aux_sym_9258 : ℝ) + 1 ≤ Θ) (h_step_4250 : (n : ℝ) ≤ Θ)
    (h_step_14765 : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (aux_sym_3331 : 1 ≤ (aux_sym_7106 : ℝ)) (h_step_33088 : Real.log aux_sym_7106 ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258) + 1) ≤ S := by
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_4700 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_step_18546 : (0 : ℝ) < aux_sym_7106 := by linarith
  have aux_sym_9176 : (0 : ℝ) < (aux_sym_9258 : ℝ) + 1 := by positivity
  have h_step_28488 : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258 ≤ (aux_sym_7106 : ℝ) * ((aux_sym_9258 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258 := by
    gcongr; linarith
  have h_step_3847 : 1 ≤ (aux_sym_7106 : ℝ) * ((aux_sym_9258 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_3331 (one_le_pow₀ (by linarith)))
      (one_le_pow₀ h_step_4700)
  have hB0 : 0 ≤ (aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258 := by positivity
  have h_step_28299 : Real.log (2 * ((aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258) + 1)
      ≤ Real.log (3 * ((aux_sym_7106 : ℝ) * ((aux_sym_9258 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_step_11388 : Real.log (3 * ((aux_sym_7106 : ℝ) * ((aux_sym_9258 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258))
      = Real.log 3 + Real.log aux_sym_7106 + n * Real.log ((aux_sym_9258 : ℝ) + 1) + aux_sym_9258 * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_step_18546.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [h_step_11388] at h_step_28299
  have aux_sym_2187 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_step_748 : Real.log ((aux_sym_9258 : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos aux_sym_9176; linarith
  have h_step_4448 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_step_28488
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul h_step_14765 h_step_4250 (by positivity) (by linarith)
    nlinarith
  have h_step_26325 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_step_4700
  have a1 : (n : ℝ) * Real.log ((aux_sym_9258 : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul h_step_4250 h_step_748 (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (aux_sym_9258 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) h_step_4448 h_step_26325 (by linarith)
  have aux_sym_8407 : Θ ≤ Θ ^ 2 := by nlinarith
  have aux_sym_6691 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have hsum : Real.log (2 * ((aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have h_step_17229 : 0 ≤ Real.log (2 * ((aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258) + 1) := Real.log_nonneg (by linarith)
  have h_step_21241 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((aux_sym_7106 : ℝ) * (aux_sym_9258 : ℝ) ^ n * ((κ : ℝ) * n) ^ aux_sym_9258) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum h_step_17229 (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end aux_sym_10207.Base.AuxNs4700.LogNs7
