module
public import Proofs.WittVector.WittMvpolyPoly20

@[expose] public section

open scoped BigOperators
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial

theorem aux_sym_1986 : finsetEvalDef := by
  intro R ι _ _ _ θ a i
  rw [eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end aux_sym_5167.aux_sym_10678.Loc
