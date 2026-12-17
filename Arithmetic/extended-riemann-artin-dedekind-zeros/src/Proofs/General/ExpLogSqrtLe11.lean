module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.Nnreal32
public import Proofs.ZMod.ZmodExpLog2
public import Proofs.General.LogSqrtNnrealLe2
public import Proofs.Metric.ZmodDistLog8
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs259

open Classical

theorem aux_sym_5317 (hH : aux_sym_9833.expNnrealDef_4) (hT : AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_step_18415 : ℝ, 0 < h_step_18415 ∧ ∀ aux_sym_10149 : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ U : ℝ) (n κ kl aux_sym_2565 aux_sym_7106 R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → AuxNs3334 ce C₁ c B x sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R → ε = (n : ℝ) ^ (-h_step_18415) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ nnrealDef_219 h * Θ ^ (C₁ + 1) → Real.log aux_sym_7106 ≤ aux_sym_10149 * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ aux_sym_7106 →
      (aux_sym_7106 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (AuxNs5245 w sc h η β n (Fin κ × Fin N) q q₁
        (auxDef_1765 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (auxDef_2033 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (auxDef_2033 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (auxDef_2033 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_step_15061, hO⟩ := AuxNs4700.exp_log_le_lem_23 hH hT
  refine ⟨h_step_15061, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun aux_sym_10149 => ?_⟩
  obtain ⟨C', hC', hM⟩ := AuxNs4700.log_sqrt_le_lem_11 C₀ C aux_sym_10149 hC₀ hC
  refine ⟨C', hC', fun ϑ A aux_sym_4395 => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A aux_sym_4395 K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl aux_sym_2565 aux_sym_7106 R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη aux_sym_8098 hR
    aux_sym_3331 hq₁ hq h_step_49558 h_step_31419 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have h_step_28230 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hε0 : 0 < ε := hS.ε_pos
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.aux_sym_4392.fld_2143
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have hS₁ : AuxNs3334 ce C₁ c₁ B x sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R := hS.mono hx0 le_rfl (le_max_left _ _)
  have h_step_11691 : AuxNs3334 ce C₁ c₀ B x sc h η ε Θ n κ kl aux_sym_2565 aux_sym_7106 R := hS.mono hx0 le_rfl (le_max_right _ _)
  have aux_sym_600 : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_28230
  have h_step_24518 : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (le_max_left _ _)) (by positivity)) hq₁
  have h_step_23626 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ aux_sym_7106 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (le_max_left _ _)) (by positivity)) h_step_31419
  have hY' : (aux_sym_7106 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17128 (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl aux_sym_2565 aux_sym_7106 R W q q₁ hS₁ hx0 hβ hβ' aux_sym_600 hR h_step_24518 hq h_step_49558 h_step_23626 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ aux_sym_7106 N q q₁ hx₁ h_step_11691.aux_sym_4392 hε hS.fld_690 hn₁ hn₂ hn₃ hn₄ aux_sym_8098 h_step_11691.fld_2450 aux_sym_3331 hU₁ hU₂
    hN₁ hK₁ hK₂ I

end aux_sym_10207.Base
