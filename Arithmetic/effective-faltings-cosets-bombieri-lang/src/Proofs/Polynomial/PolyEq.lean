module
public import Proofs.Polynomial.PolyCoeff6
public import Proofs.NumberField.NumberFieldPolyPrime2

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs3668

theorem aux_lem_9443 (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - auxDef_898 r A / 2 := by
  unfold auxDef_898
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end AuxNs3668

open AuxNs3668 in
theorem aux_lem_30237 : AuxNs3668 := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : polyLogCoeffDef (3 * f.natDegree) (1 / 4) A := aux_sym_5167.AuxNs6011.aux_lem_4053 (by omega) hF
  have h_step_21241 : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have h_step_7688 := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk h_step_21241
    (hB f H A hsep hr hH hL) X
  rw [aux_lem_9443] at h_step_7688
  exact h_step_7688

end aux_sym_5167.AuxNs6011.AuxNs3439
