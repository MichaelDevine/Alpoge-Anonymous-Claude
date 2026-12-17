module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem AuxNs2547.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : AuxNs2547 x y G) : Irreducible G := by
  have := h.aux_lem_142
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.aux_eq_lem_276] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end aux_sym_5167.aux_sym_3096
