module
public import Proofs.Measure.MeasureZmodNnreal25
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem log_le_lem_729 {X : aux_sym_1797 → Bool} (hX : Loc X) {p : ℝ} (hp : aux_sym_297 (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have aux_sym_2439 : 0 ≤ aux_sym_297 (fun o => X o = true) := aux_sym_1069.aux_sym_9130 _
  have hp0 : 0 ≤ p := aux_sym_2439.trans hp
  have hf := log_card_le_lem_33 hX false
  have hcg : (aux_sym_297 fun ω => X ω ≠ false) = aux_sym_297 (fun o => X o = true) := aux_sym_1069.aux_eq_lem_4678 fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (aux_sym_297 fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_2439, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have aux_sym_7560 := Real.log_two_lt_d9
  have h_step_11697 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_step_46913 : 0 < 1 - p := by linarith
  have h_step_24100 : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self h_step_46913.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have aux_sym_5010 : (aux_sym_297 fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp h_step_11697.le, mul_le_mul_of_nonneg_left aux_sym_7560.le hp0]
  linarith

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
