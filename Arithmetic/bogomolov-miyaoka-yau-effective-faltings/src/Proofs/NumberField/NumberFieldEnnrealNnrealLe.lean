import Proofs.NumberField.NumberFieldEnnrealNnreal3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs2549

theorem aux_le_lem_4474 (e : ℕ) (k : Unit) (i : Fin e) : (AuxNs4651.ev 0 e k i).natAbs ≤ 1 := by
  rw [AuxNs4651.aux_eq_lem_10329]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end AuxNs2549

theorem aux_lem_32985 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_4492 := by
  intro h_step_48409 A e S hS
  have h := h_step_48409 A (AuxNs4651.ev 0 e) S 1 hS one_ne_zero (AuxNs2549.aux_le_lem_4474 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
