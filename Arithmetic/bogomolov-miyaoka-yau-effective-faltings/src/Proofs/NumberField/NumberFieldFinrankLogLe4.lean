module
public import Proofs.NumberField.NumberFieldFinrankLogLe6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem aux_sym_7691 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (h_step_55577 aux_sym_966 aux_sym_4889 aux_sym_5055 aux_sym_7133 aux_sym_9992 : aux_sym_9762 F → ℝ)
    (T : Finset (aux_sym_9762 F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : aux_sym_4889.support.Finite) (hfA : aux_sym_5055.support.Finite) (hK : ∀ w, |h_step_55577 w - aux_sym_4889 w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |aux_sym_966 w - aux_sym_5055 w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, aux_sym_7133 w ≤ aux_sym_9992 w + Real.log (w.bound N))
    (hB : (∑ᶠ w, aux_sym_4889 w) + ∑ w ∈ T, (aux_sym_9992 w - w.aux_sym_4393) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, aux_sym_5055 w + E₀)
    (h_step_16022 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, aux_sym_5055 w) :
    (∑ᶠ w, h_step_55577 w) + ∑ w ∈ T, (aux_sym_7133 w - w.aux_sym_4393) ≤
      E₀ + ε * ∑ᶠ w, aux_sym_966 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with h_step_47527
  set L'' : ℝ := Real.log (N'' : ℕ) with h_step_32353
  set S : ℝ := ∑ᶠ w, aux_sym_5055 w with hS
  have h_step_14704 : 0 ≤ L := Real.log_natCast_nonneg _
  have h_step_26587 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (finrank_log_le_of_number_field_lem_29 hL N h_step_55577 aux_sym_4889 hfK hK).2
  have hAs := (finrank_log_le_of_number_field_lem_29 hL N aux_sym_966 aux_sym_5055 hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (aux_sym_7133 w - w.aux_sym_4393) ≤ ∑ w ∈ T, (aux_sym_9992 w - w.aux_sym_4393) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (aux_sym_7133 w - w.aux_sym_4393) ≤ ∑ w ∈ T, ((aux_sym_9992 w - w.aux_sym_4393) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [finrank_log_le_of_number_field_lem_14 hL N T]
  have h_step_52683 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h_step_19773 : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans h_step_16022 h_step_19773
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have h_step_6668 : ε * S ≤ ε * ∑ᶠ w, aux_sym_966 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, aux_sym_966 w + 2 * d * L by linarith) hε0.le]
  nlinarith

end aux_sym_5167.AuxNs416.AuxNs973
