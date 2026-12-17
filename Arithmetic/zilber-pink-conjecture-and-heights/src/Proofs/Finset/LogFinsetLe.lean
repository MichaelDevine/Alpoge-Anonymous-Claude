import Proofs.General.AuxModule11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_5167.aux_sym_10058

namespace AuxNs6256

theorem log_le_lem_568 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end AuxNs6256

theorem aux_lem_19678 (aux_sym_9676 : AuxNs3802.logFinsetSumDef_4) : AuxNs6256 := by
  intro A k E e he hR
  have h := aux_sym_9676 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := AuxNs6256.log_le_lem_568 E.H E.aux_sym_5734 hR
  have hsq : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
