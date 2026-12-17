module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77

open Classical

theorem exp_log_le_lem_92 (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : AuxStruct286) (h η ε₁ : ℝ) (M : ℕ), AuxNs4777.LogStruct9 ce c'' B x sc h → LogStruct c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    aux_sym_7357.auxDef_12108 sc ∧ ∃ g : aux_sym_6503, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ AuxNs1240 c₀ sc g ∧ aux_sym_4585 c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' aux_sym_1661 ce h_step_15648 h_step_12304 B x Θ sc h η ε₁ M hS hSt hε0 aux_sym_3785 h_step_49939
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) aux_sym_1661
  have aux_sym_514 : 2500 ≤ c'' := le_trans (le_max_right _ _) aux_sym_1661
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have h_step_2671 : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hSt.pow_le
  have h_step_8675 : 8 * Θ ≤ sc.T := by
    have := h_step_2671 2 (by omega)
    nlinarith
  have h_step_7507 : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := h_step_2671 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ aux_sym_9572
  have hh : sc.T ^ c'' ≤ h := hS.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := h_step_39800.trans hh
  have h_step_7459 : (0 : ℝ) < h := by linarith
  have hη := hSt.aux_sym_10092
  have h_step_11120 := hSt.eta
  have h_step_7931 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_step_10391 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_29624 : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.aux_sym_6187
    norm_num at *
    linarith
  have h_step_30179 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h_step_29624
      _ = 2 := Real.exp_log (by norm_num)
  have aux_sym_4140 : aux_sym_7357.auxDef_12108 sc := by
    unfold aux_sym_7357.auxDef_12108
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (h_step_2671 _ aux_sym_514)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.aux_sym_4386
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := h_step_2671 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg h_step_41466.le]
        norm_cast
      rw [e1, hS.aux_sym_3761]
      exact inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  have h_step_42554 : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have h_step_49640 : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have h_step_21655 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have h_step_39972 : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos h_step_49640
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with aux_sym_8910
  set aux_sym_2565 := ⌈Real.log 2 / η⌉₊ with h_step_22961
  have h_step_26592 : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_step_21655 hη.le)
  have h_step_3195 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_step_10391.le hη.le)
  have h_step_43163 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_step_18224 : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right h_step_26592 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_step_51205 : (aux_sym_2565 : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right h_step_3195 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_step_36783 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr h_step_18224
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log h_step_49640]
      _ ≤ Θ * 2 := mul_le_mul h_step_49939 h_step_30179 (Real.exp_pos _).le h_step_23845
      _ = 2 * Θ := mul_comm _ _
  have h_step_17423 : Real.exp ((aux_sym_2565 : ℝ) * η) ≤ 4 := by
    calc Real.exp ((aux_sym_2565 : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_step_51205
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have h_step_2236 : ((kl + aux_sym_2565 : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_step_39972 h_step_11120 (inv_nonneg.mpr hη.le) h_step_23845
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul h_step_7931.le h_step_11120 (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have h_step_27655 : Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((aux_sym_2565 : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul h_step_36783 h_step_17423 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have h_step_18296 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_step_51269 : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right h_step_7459.le (Real.exp_le_one_iff.mpr (by linarith))
  have h_step_45916 : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos h_step_7459 (Real.exp_pos _)
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  obtain ⟨g, h_step_17464, h_step_27380, h_step_18697⟩ : ∃ g : aux_sym_6503, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + aux_sym_2565 :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + aux_sym_2565, h_step_45916, hη, by linarith [hSt.aux_sym_6187]⟩, rfl, rfl, rfl⟩
  have h_step_45884 : g.β * sc.T ≤ h * sc.T := by
    rw [h_step_17464]
    exact mul_le_mul_of_nonneg_right h_step_51269 h_step_41466.le
  have h_step_16801 : 0 ≤ g.β * sc.T := by
    rw [h_step_17464]
    exact mul_nonneg h_step_45916.le h_step_41466.le
  have h_step_14685 : ∀ a : ℕ, a + 1 ≤ c'' → aux_sym_4585 a sc g sc.T := by
    intro a ha
    unfold aux_sym_4585
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.fld_1650, ?_, hS.aux_sym_3345⟩
    · rw [h_step_18697]
      exact h_step_2236
    · rw [h_step_18697, h_step_27380]
      exact h_step_27655
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ aux_sym_9572 ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [h_step_17464, h_step_18296]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (h_step_36783.trans (by linarith)) (pow_pos h_step_41466 a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ h_step_16801 h_step_45884 a).trans ((pow_le_pow_right₀ h_step_36435 (by omega)).trans hS.aux_sym_4805)
    · exact (pow_le_pow_left₀ h_step_16801 h_step_45884 a).trans ((pow_le_pow_right₀ h_step_36435 (by omega)).trans hS.fld_1990)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))
      linarith
  refine ⟨aux_sym_4140, g, h_step_27380, h_step_18697, ?_, ?_, h_step_14685 c hcc, ?_, ?_⟩
  · rw [h_step_17464]
    exact h_step_18296
  · unfold AuxNs1240
    refine ⟨⟨?_, ?_⟩, h_step_14685 c₀ hc0⟩
    · rw [hS.aux_sym_3761]
      exact inv_anti₀ (pow_pos h_step_41466 _) (pow_le_pow_right₀ aux_sym_9572 h_step_15648)
    · rw [h_step_17464, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (h_step_36783.trans (by linarith)) (inv_nonneg.mpr h_step_7459.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.fld_2550
  · exact (pow_le_pow_left₀ h_step_16801 h_step_45884 c).trans ((pow_le_pow_right₀ h_step_36435 (by omega)).trans hS.fld_2759)
  · have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
    exact (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans hS.fld_1383

end aux_sym_10207.AuxNs259.AuxNs6601
