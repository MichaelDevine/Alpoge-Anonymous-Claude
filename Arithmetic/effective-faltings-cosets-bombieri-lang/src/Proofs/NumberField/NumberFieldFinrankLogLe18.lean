module
public import Proofs.Computability.Computable88
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe13

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open aux_sym_5167.AuxNs1607 aux_sym_5167.AuxNs1607.AuxNs1168 NumberField Height Real Module

namespace AuxNs964

theorem log_le_lem_268 (d J : ℝ) (hd : 1 ≤ d) (aux_sym_5952 : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) aux_sym_5952
  have h_step_11388 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left h_step_11388 (mul_nonneg (by positivity) aux_sym_5952)
  nlinarith

end AuxNs964

open AuxNs964 in
theorem aux_lem_19262 : AuxNs964 := by
  intro hFG h_step_29835 hDL h_step_42762 d F _ _ hd S J aux_sym_5952 hS hgen
  obtain ⟨T, hTS, hTcard, h_step_34611⟩ := hFG F S hgen
  obtain ⟨c, hc, h_step_23200⟩ := h_step_29835 F T h_step_34611
  obtain ⟨n, hn, hnle, h_step_34022⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := finrank_sum_le_of_number_field_lem_3 F T c J aux_sym_5952 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := finrank_le_of_number_field_lem_10 F _ n hn hnle
  have h1 := hDL F _ h_step_34022 (intermediate_field_eq_of_number_field_lem_2 F _ n hn h_step_23200)
  have h2 := h_step_42762 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have aux_sym_5417 := (log_le_log hdisc h1).trans h2
  subst hd
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_35628 : (0 : ℝ) ≤ J := zero_le_one.trans aux_sym_5952
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) aux_sym_5952
  have hC := log_le_lem_268 (finrank ℚ F : ℝ) J aux_sym_1538 h_step_35628
  have hD : ((auxDef_7437 (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold auxDef_7437; push_cast; ring
  rw [hD]
  linarith

end aux_sym_5167.AuxNs1607.AuxNs3439
