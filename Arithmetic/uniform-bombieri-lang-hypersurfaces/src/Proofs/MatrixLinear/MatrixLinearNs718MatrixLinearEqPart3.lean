import Proofs.ArtinGalois.MatrixLinearNs718ArtinGaloisStruct624
import Proofs.ArtinGalois.ArtinGaloisNs32AbsSumProd
set_option autoImplicit false
namespace MatrixLinearNs2160.MatrixLinearNs718
open Submodule
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : IsAbsNeZeroPred40 := fun _ _ _ _ _ _ _ _ _ x X s _ h k => ArtinGaloisNs32.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 fun j => ArtinGaloisNs32.mvpoly_poly_eq_lem _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem mvpoly_poly_eq_lem_638 : ValStruct46 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => ArtinGaloisNs32.mvpoly_poly_eq_lem_638 i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end MatrixLinearNs2160.MatrixLinearNs718
