module
public import Mathlib

@[expose] public section

namespace AuxNs3019.AuxNs6261.AuxNs863
open Finset

theorem aux_lem_82 (R r : ℕ) (a Z : ℤ) :
    #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ r := by
  calc #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ #(range r) := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => (Z - a - (j : ℤ) - 1).toNat) ?_ ?_
        · intro j hj
          simp at hj ⊢
          omega
        · intro j hj k hk h
          simp at hj hk h
          omega
    _ = r := Finset.card_range r

end AuxNs3019.AuxNs6261.AuxNs863
