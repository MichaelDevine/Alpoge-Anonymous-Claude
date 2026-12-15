module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246

theorem core_arithmetic_prop_lem_782 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsIffPred16) (remainder : PolyNatDegStruct4) (roots : IsPolynomialRingsEqPred506) (encoding : MvpolyPolyCoeffStruct44)
    (spanning : IsMvpolyPolyLePred50) (h_step_hyp_11690 : IsMvpolyPolyExistsPred28) (integral : IsMvpolyPolyExistsPred6)
    (clause : IsPolynomialRingsEqPred1496) (witness : IsPolynomialRingsEqPred668) (polynomial_rings_eq_lem_6168 : IsMvpolyPolyExistsPred178) (valid : IsPolynomialRingsEqPred646) :
    Arithmetic2.V.WittSubspaceNs66.IsPolynomialRingsEqPred1338 := fun a G G' h =>
  ⟨witness witt_subspace_eq_of_mvpoly_poly_lem_350 encoding spanning (clause witt_subspace_eq_of_mvpoly_poly_lem_350 (roots remainder) h_step_hyp_11690 integral) a G G' h,
    valid (roots remainder) polynomial_rings_eq_lem_6168 a G G' h⟩

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
