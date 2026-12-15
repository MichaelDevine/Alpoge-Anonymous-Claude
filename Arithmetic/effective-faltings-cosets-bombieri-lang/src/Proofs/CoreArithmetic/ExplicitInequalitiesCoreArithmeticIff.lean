module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCombinatoricsGraphNs1026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

private theorem core_arithmetic_iff_lem_218 (z n : ℕ) :
    IsPrimeLePred120 z (n + z.factorial ^ 2) ↔ IsPrimeLePred120 z n := by
  unfold IsPrimeLePred120
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem core_arithmetic_eq_lem_7322 : IsCoreArithmeticIffPred58 := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [IsCoreArithmeticLePred280, e, core_arithmetic_iff_lem_218]

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
