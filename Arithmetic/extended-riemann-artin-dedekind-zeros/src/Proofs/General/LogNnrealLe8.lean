module
public import Proofs.General.LogSqrtNnreal3
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

namespace LogNnrealNs

theorem aux_sym_216 (h T M x N' N'' P Q m e e2 aux_sym_6754 aux_sym_10151 aux_sym_3296 aux_sym_1247 : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (h_step_2030 : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (h_step_13241 : aux_sym_3296 ≤ h) (hN' : N' ≤ M) (h_step_38428 : 0 ≤ N')
    (h_step_48616 : N'' ≤ M) (h_step_18686 : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (h_step_17208 : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (aux_sym_5187 : e2 ≤ x) (h_step_50953 : 0 ≤ e2)
    (hl : 0 ≤ aux_sym_1247) (aux_sym_2961 : aux_sym_1247 ≤ 1) (h_step_40752 : aux_sym_6754 ≤ 5 * x ^ 5) (h_step_33477 : aux_sym_10151 ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * aux_sym_1247) + h * P * aux_sym_6754 + aux_sym_3296) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * aux_sym_1247) + h * Q * aux_sym_10151 ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * aux_sym_1247) + h * Q * aux_sym_10151 + aux_sym_3296)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have h_step_28891 : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have h_step_13945 : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have h_step_48318 : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := h_step_48318.trans h_step_2030
  have h_step_53326 : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have h_step_26736 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have h_step_13490 : 0 ≤ h * M := mul_nonneg hh M0
  have h_step_16383 : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one h_step_13945)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := h_step_2030
  have h_step_30850 : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one h_step_13945)
  have h_step_21529 : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_step_16383 hh
  have h_step_12658 : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have h_step_23329 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * aux_sym_1247 ≤ x := (mul_le_of_le_one_right he0 aux_sym_2961).trans he
  have aux_sym_10532 : 0 ≤ e * aux_sym_1247 := mul_nonneg he0 hl
  have h_step_29288 : e2 * aux_sym_1247 ≤ x := (mul_le_of_le_one_right h_step_50953 aux_sym_2961).trans aux_sym_5187
  have h_step_39886 : 0 ≤ e2 * aux_sym_1247 := mul_nonneg h_step_50953 hl
  have h_step_33616 : m * (e * aux_sym_1247) ≤ x * x := mul_le_mul hm el aux_sym_10532 x0
  have h_step_22793 : m * (e2 * aux_sym_1247) ≤ x * x := mul_le_mul hm h_step_29288 h_step_39886 x0
  have aux_sym_7635 : h * P * m * (e * aux_sym_1247) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * aux_sym_1247) = (h * P) * (m * (e * aux_sym_1247)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) h_step_33616 (mul_nonneg hm0 aux_sym_10532) h_step_13490
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_step_53326 h_step_13490
      _ = h * (M * x ^ 6) := by ring
  have aux_sym_4725 : h * P * aux_sym_6754 ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * aux_sym_6754 ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left h_step_40752 (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) h_step_13490
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have aux_sym_5959 : aux_sym_3296 ≤ h * (M * x ^ 6) := h_step_13241.trans (le_mul_of_one_le_right hh h_step_28891)
  have hI : h * P * m * (e * aux_sym_1247) + h * P * aux_sym_6754 + aux_sym_3296 ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one h_step_28891); linarith
  have aux_sym_7167 : h * Q * m * (e2 * aux_sym_1247) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * aux_sym_1247) = (h * Q) * (m * (e2 * aux_sym_1247)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) h_step_22793 (mul_nonneg  hm0 h_step_39886) h_step_13490
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left h_step_53326 h_step_13490
      _ = h * (M * x ^ 6) := by ring
  have aux_sym_4350 : h * Q * aux_sym_10151 ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * aux_sym_10151 ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left h_step_33477 (mul_nonneg hh h_step_17208)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * aux_sym_1247) + h * P * aux_sym_6754 + aux_sym_3296) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI h_step_38428
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have aux_sym_5952 : 10 * (h * Q * m * (e2 * aux_sym_1247) + h * Q * aux_sym_10151 + aux_sym_3296) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * aux_sym_1247) + h * Q * aux_sym_10151 + aux_sym_3296)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left aux_sym_5952 h_step_18686
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right h_step_48616 (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end LogNnrealNs

theorem log_le_lem_460 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * aux_sym_3095 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  refine ⟨max c ⌈2 * aux_sym_7430 C A₁ a + 7⌉₊, ?_⟩
  intro aux_sym_4323 h_step_19795 B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, h_step_26633, -, -, -, h_step_25149, h_step_40592, h_step_36920, h_step_26304, h_step_45819, h_step_51285, h_step_22032, -, -, h_step_37784, h_step_37224, h_step_21122⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
  have h_step_23697 : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) h_step_23697
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have aux_sym_9176 : (0 : ℝ) ≤ C := le_trans zero_le_one h0.fld_1604
  have hp0 : 0 ≤ aux_sym_7430 C A₁ a := by
    unfold aux_sym_7430 aux_decl_362
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (aux_sym_2730 C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) aux_sym_9176) h1) h3
    linarith [h0.fld_131]
  have hM1 : 1 ≤ x ^ aux_sym_7430 C A₁ a := Real.one_le_rpow x1 hp0
  have aux_sym_9572 : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.aux_sym_5686
  have h_step_13241 : T ^ c ≤ h := (pow_le_pow_right₀ aux_sym_9572 (le_of_max_le_left h_step_19795)).trans hW.fld_2143
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one aux_sym_9572) c) h_step_13241
  have h_step_2030 : (x ^ aux_sym_7430 C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * aux_sym_7430 C A₁ a + 7) = (x ^ aux_sym_7430 C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * aux_sym_7430 C A₁ a + 7 = aux_sym_7430 C A₁ a + aux_sym_7430 C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * aux_sym_7430 C A₁ a + 7) ≤ x ^ ((⌈2 * aux_sym_7430 C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have aux_sym_755 : x ^ ⌈2 * aux_sym_7430 C A₁ a + 7⌉₊ ≤ x ^ aux_sym_4323 := pow_le_pow_right₀ x1 (le_of_max_le_right h_step_19795)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (aux_sym_755.trans hW.aux_sym_5686)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.fld_2754
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have h_step_54988 : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.aux_sym_2600
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have h_step_31004 : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.fld_2354]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have h_step_17229 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_2961 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.fld_412
  have aux_sym_3785 : ε ≤ 1 := hW.aux_sym_4997.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have aux_sym_5396 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have h_step_2826 : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_step_37784 aux_sym_9176
        _ = 4 * C / cp := by ring
        _ ≤ x := h_step_21122
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul aux_sym_3785 hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have aux_sym_8119 : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) aux_sym_2961).trans h_step_51285
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h_step_17229) aux_sym_8119 2
    have aux_sym_9222 : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have aux_sym_8421 : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.aux_sym_5133.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have h_step_11582 : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have aux_sym_989 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.fld_807; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul h_step_2826 hb aux_sym_989 x0.le
      _ = 4 * x ^ 4 := by ring
  have h_step_49382 : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → aux_sym_3095 C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ aux_sym_5944
    unfold aux_sym_3095
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_9176
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right h_step_37224 (add_nonneg aux_sym_5944 (sq_nonneg x))
  have h_step_40752 : aux_sym_3095 C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := h_step_49382 _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have h_step_33477 : aux_sym_3095 C n (aux_sym_3095 C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := h_step_49382 _ _ h_step_40752 (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ aux_sym_7430 C A₁ a := by
    have := h_step_45819.trans h_step_26633; push_cast at this; exact this
  have h_step_37398 : (1 : ℝ) ≤ N' := by exact_mod_cast h_step_25149
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ aux_sym_7430 C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 h_step_37398
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ aux_sym_7430 C A₁ a := hPN
  exact LogNnrealNs.aux_sym_216 h T (x ^ aux_sym_7430 C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) h_step_23697 hM1 h_step_2030 hh
    h_step_13241 (h_step_36920.trans h_step_26633) (Nat.cast_nonneg _) h_step_26304 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) h_step_54988
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) h_step_31004 (Nat.cast_nonneg _) h_step_17229 aux_sym_2961 h_step_40752 h_step_33477

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

