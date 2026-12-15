module
public import Proofs.WittSubspace.LocCoprimeInjCoeff

@[expose] public section

open scoped BigOperators
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial

theorem coeff_mem_of_poly_card_lem : SumProdStruct := by
  intro R ι _ _ _ θ a i
  rw [eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Arithmetic2.WittSubspaceWeightNs10.Loc
