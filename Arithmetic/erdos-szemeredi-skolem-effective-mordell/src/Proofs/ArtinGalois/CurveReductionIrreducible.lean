module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem ArtinGaloisNs1122.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : ArtinGaloisNs1122 x y G) : Irreducible G := by
  have := h.matrix_linear_eq_lem_48
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.matrix_linear_eq_of_lin_indep_nat_deg_lem] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end Arithmetic2.CurveReduction
