module
public import Proofs.General.LogSqrtNnreal3
public import Proofs.Topology.FilterLogNnrealEq3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

set_option maxHeartbeats 800000 in
theorem log_le_lem_684 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_step_18448 : ℕ, ∀ aux_sym_4323 : ℕ, h_step_18448 ≤ aux_sym_4323 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogStruct2 aux_sym_4323 B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + h_step_9651 ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + h_step_9651 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := aux_le_lem_6084 C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * aux_sym_7430 C A₁ a⌉₊, fun aux_sym_4323 h_step_19795 B => ⟨max x₀ 100, fun x hx η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h_step_35146, h_step_32936, -, h_step_25149, -, hN', h_step_48616, hM, h_step_51285, hn1, -, -, h_step_37784, h_step_37224, h_step_21122⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ aux_sym_7430 C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 h_step_48616
  have h_step_6518 : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.fld_157
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have h_step_24321 : (100 : ℝ) ≤ P := h_step_6518.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have h_step_13890 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    h_step_24321.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have aux_sym_9572 : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hW.fld_2143
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  have h_step_44540 : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * aux_sym_7430 C A₁ a ≤ (aux_sym_4323 : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * aux_sym_7430 C A₁ a ≤ aux_sym_4323 :=
        (Nat.le_ceil _).trans (by exact_mod_cast h_step_19795)
      linarith
    have aux_sym_5406 := aux_le_lem_917 hW.aux_sym_5686 hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert aux_sym_5406 using 2
    push_cast
    ring
  have h_step_49552 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_10464 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have h_step_40482 : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have h_step_22115 : P ^ 10 ≤ T := h_step_44540.trans hT
  have h_step_46413 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_28299 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_19161 : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.aux_sym_2600
  have hm : (m : ℝ) ≤ x := hmn.trans h_step_19161
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have h_step_26918 : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_step_46413.le
  have aux_sym_8119 : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_step_28299).trans h_step_51285
  have aux_sym_9176 : (0 : ℝ) ≤ C := by linarith [h0.fld_1604]
  have h_step_5293 : C ≤ P := h_step_37224.trans hxP
  have h_step_40389 : (N' : ℝ) ≤ P := hN'.trans h5
  have h_step_14462 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.fld_2641.le).trans h0.fld_2754
  have hE : E ≤ x ^ 3 := hW.aux_sym_5133.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_19161 3)
  have h_step_19831 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_step_33420 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have h_step_36451 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have h_step_21241 : 8 * P ^ 5 ≤ P ^ 10 := by
    have h_step_5302 := h_step_13890 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have h_step_37854 : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have h_step_12645 : C * (N' : ℝ) ≤ P * P := mul_le_mul h_step_5293 h_step_40389 (Nat.cast_nonneg _) hP0
  have h_step_48058 : 0 ≤ h_step_9651 := by linarith
  have h_step_55592 : 0 ≤ h_step_9651 ^ C := Real.rpow_nonneg h_step_48058 C
  have h_step_40367 : 100 + h_step_9651 ^ C ≤ P + P := add_le_add h_step_24321 (h_step_32936.trans h5)
  have aux_sym_10106 : C * N' * (100 + h_step_9651 ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + h_step_9651 ^ C) ≤ P * P * (P + P) :=
          mul_le_mul h_step_12645 h_step_40367 (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have h_step_4207 : 0 ≤ C * (N' : ℝ) * (100 + h_step_9651 ^ C) :=
    mul_nonneg (mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h_step_35146.trans (h3.trans (h4.trans h5))).trans (h_step_40482.trans h_step_44540)
  · exact h_step_40389.trans (h_step_40482.trans h_step_44540)
  · exact h_step_48616.trans (h_step_40482.trans h_step_22115)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm aux_sym_8119 h_step_26918 hx0
      linarith
    have h_step_8041 : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have aux_sym_7472 : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) h_step_8041
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (h_step_36451 3) (by norm_num)) h_step_8041 (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left aux_sym_7472 aux_sym_8602
      _ = h * T / 4 := by ring
  · have h_step_15580 : ε * n ≤ 1 := by
      have hε := hW.aux_sym_4997
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.fld_412
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have aux_sym_2439 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.fld_412 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have aux_sym_4074 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h_step_26918 aux_sym_8119 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul h_step_15580 aux_sym_4074 (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have h_step_27881 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_19161 2
    have h_step_12706 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.fld_807, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_step_37784 aux_sym_9176
          _ = 4 * C / cp := by ring
          _ ≤ x := h_step_21122
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc h_step_12706).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm aux_sym_8119 h_step_26918 hx0
      linarith
    have h_step_27404 : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB h_step_37854
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (h_step_36451 4) (by norm_num)) (by positivity) hP0
      have aux_sym_7098 : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [h_step_13890 5 (by norm_num)]
      exact s1.trans (s2.trans aux_sym_7098)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_step_27404 aux_sym_8602
  · have h_step_18055 : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [h_step_13890 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact aux_sym_10106.trans (h_step_18055.trans (h_step_44540.trans h_step_49552))
  · have h_step_9506 : (300 : ℝ) ≤ P ^ 3 := by
      have h_step_54981 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_24321 3
      norm_num at h_step_54981
      linarith
    have aux_sym_7472 : 10 * (C * N' * (100 + h_step_9651 ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + h_step_9651 ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + h_step_9651 ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul h_step_48616 aux_sym_7472 (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_step_13890 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (h_step_44540.trans h_step_49552)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul h_step_48616 h_step_12645 (mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 h_step_5293 aux_sym_9176 (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_step_13890 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := h_step_44540.trans aux_sym_10464
    have h_step_39840 : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub aux_sym_4786, Real.rpow_one]
    rw [h_step_39840]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum aux_sym_4786.le

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
