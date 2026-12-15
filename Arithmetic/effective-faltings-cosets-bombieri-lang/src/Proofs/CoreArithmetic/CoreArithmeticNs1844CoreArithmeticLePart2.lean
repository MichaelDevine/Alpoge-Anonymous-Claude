module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdExistsPred20

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement

namespace CoreArithmeticNs3102

theorem core_arithmetic_le_lem_4814 (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem coprime_abs_le_lem_2 (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (naturalRadical 0) (core_arithmetic_le_lem_4814 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (naturalRadical 0) (core_arithmetic_le_lem_4814 a)
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end CoreArithmeticNs3102

theorem prod_le_lem_88 : CoreArithmeticNs3102 := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [naturalRadical]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (CoreArithmeticNs3102.coprime_abs_le_lem_2 _ _).trans (Nat.mul_le_mul_left _ ih)

end Arithmetic2.CoreArithmeticNs1844
