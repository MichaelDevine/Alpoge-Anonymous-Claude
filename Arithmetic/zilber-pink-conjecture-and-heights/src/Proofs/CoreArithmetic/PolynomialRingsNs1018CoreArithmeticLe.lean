import Proofs.PolynomialRings.PolynomialRingsNs1018ArtinGaloisNs674

open scoped NNReal
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open Arithmetic2.E Arithmetic2.E.WittSubspaceNs908

variable [PolynomialRingsNs10]

theorem core_arithmetic_le_lem_530 : PolynomialRingsStruct70 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ PolynomialRingsNs10.sz k := by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega
  have hM : ∀ m : ι, absDef_454 x m ≤ 1 := fun m => by
    unfold absDef_454
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show absDef_50 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
