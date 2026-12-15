import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738

open scoped NNReal
namespace ExplicitBounds.MatrixLinearNs2654

variable [PolynomialRingsNs10]

theorem core_arithmetic_le_lem_736 : PolynomialRingsStruct200 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ PolynomialRingsNs10.sz k := by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega
  have hM : ∀ m : ι, absDef_326 x m ≤ 1 := fun m => by
    unfold absDef_326
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show IsSuppLePred2 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ExplicitBounds.MatrixLinearNs2654
