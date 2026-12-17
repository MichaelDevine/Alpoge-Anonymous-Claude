module

public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

private theorem log_le_lem_128 (c' : ℕ) {T Θ aux_sym_2776 : ℝ} (hΘ : 100 ≤ Θ)
    (aux_sym_5406 : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ aux_sym_2776) (aux_sym_5417 : Real.log aux_sym_2776 ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ aux_sym_2776 * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_9572 : 1 ≤ T := le_trans (one_le_pow₀ h_step_36657) aux_sym_5406
  have aux_sym_4786 : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_49391 : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert aux_sym_5406 using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have aux_sym_1427 : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have h_step_40367 : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have h_step_8675 : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) h_step_49391
  have h_step_52458 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have h_step_8625 : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow aux_sym_4786]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (aux_sym_2776 * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have h_step_12408 : 0 < aux_sym_2776 := by linarith
    have e1 : aux_sym_2776 * T ^ c' = Real.exp (Real.log aux_sym_2776 + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log h_step_12408, Real.exp_nat_mul, Real.exp_log aux_sym_4786]
    rw [e1, Real.exp_le_exp, h_step_8625]
    nlinarith
  have h_step_12133 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h_step_21208 : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have h_step_18664 : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) h_step_12133, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 h_step_12133)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) h_step_12133)
  · have aux_sym_4074 : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log h_step_18664 (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [aux_sym_4074]
    have hm := mul_le_mul_of_nonneg_left aux_sym_1427 hs0.le
    nlinarith

theorem log_nnreal_le_lem_40 (hH : expNnrealDef_4) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    (∀ (α : AuxStruct196 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AuxNs3805 sc Q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))) →
    ∀ aux_sym_2776 : ℝ, 1 ≤ aux_sym_2776 → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), aux_sym_2776 * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS h_step_20624 aux_sym_2776 hR aux_sym_5417
  obtain ⟨Q, h_step_8187, hQR, h_step_18382, h_step_6071⟩ := log_le_lem_128 c' hS.aux_sym_1209 hS.fld_748 hR aux_sym_5417
  have : NeZero Q := ⟨by omega⟩
  have h_step_41466 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have h_step_22781 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, h_step_6071, ⟨fun α => (h_step_20624 α Q h_step_18382 h_step_22781).some⟩⟩

end aux_sym_10207.Filter
