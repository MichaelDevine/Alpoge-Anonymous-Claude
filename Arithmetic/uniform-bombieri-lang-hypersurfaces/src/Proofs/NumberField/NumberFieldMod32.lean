module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.NumberField.NumberFieldFinrankIdealLe11
public import Proofs.Prime.PrimeLogFinsetLe6

@[expose] public section

namespace AuxNs3019.AuxNs273

open NumberField Module Real

theorem aux_lem_5676 : numberFieldFinrankLogDef_16 := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := log_le_of_prime_lem hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact finrank_ideal_le_of_number_field_lem_13 hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end AuxNs3019.AuxNs273
