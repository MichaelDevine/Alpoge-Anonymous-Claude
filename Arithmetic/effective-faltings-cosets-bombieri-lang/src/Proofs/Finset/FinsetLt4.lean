module
public import Proofs.Finset.FinsetProd6

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157

namespace AuxNs5331

theorem aux_lt_lem_935 (m : ℕ) : 0 < aux_sym_9553 m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem aux_le_lem_9680 (a b : ℕ) : aux_sym_9553 (a * b) ≤ aux_sym_9553 a * aux_sym_9553 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (aux_sym_9553 0) (aux_lt_lem_935 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (aux_sym_9553 0) (aux_lt_lem_935 a)
  unfold aux_sym_9553
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end AuxNs5331

theorem aux_lem_10045 : AuxNs5331 := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_9553]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (AuxNs5331.aux_le_lem_9680 _ _).trans (Nat.mul_le_mul_left _ ih)

end aux_sym_5167.AuxNs3164
