module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem zmod_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v core_arithmetic_eq_lem_15176
    have artin_galois_le_lem_3434 : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← artin_galois_le_lem_3434, h], by rw [← artin_galois_le_lem_3434, h]⟩
    · have h' := hcon v core_arithmetic_eq_lem_15176 h
      exact Or.inr ⟨by rw [← artin_galois_le_lem_3434, h', Pi.neg_apply], by rw [← artin_galois_le_lem_3434, h', Pi.neg_apply]⟩
  have linear_recurrence_eq_lem_476 := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have linear_recurrence_eq_lem_486 := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have linear_recurrence_eq_lem_500 := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have hc : g.1 1 0 = 0 := by rcases linear_recurrence_eq_lem_476 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases linear_recurrence_eq_lem_486 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at linear_recurrence_eq_lem_500
  rcases linear_recurrence_eq_lem_500 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end Corollaries
