module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
variable {G : ℕ → ℕ}

namespace CoreArithmeticNs134
variable (h : CoreArithmeticNs134 G)
include h

theorem core_arithmetic_eq_lem_13166 : PolynomialRingsNs10.CoreArithmeticNs1630 G := h.1

theorem nat_deg_ne_zero_of_coeff_lem : PolynomialRingsNs10.WittSubspaceNs60 G := h.2.1

theorem dependent : PolynomialRingsNs10.WittSubspaceStruct6 G := h.2.2.1

theorem tendsto_exists_lem : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := h.2.2.2.2.2.2.2.1

theorem norm : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := h.2.2.2.2.2.2.2.2.1

theorem schemes_curves_prop_of_mvpoly_poly_lem : PolynomialRingsNs10.ArtinGaloisNs90 G := h.2.2.2.2.2.2.2.2.2.1

theorem witt_subspace_eq_lem_48 : PolynomialRingsNs10.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end CoreArithmeticNs134

namespace CoreArithmeticNs1630
variable (h : PolynomialRingsNs10.CoreArithmeticNs1630 G) {E : ArtinGaloisNs758} {g : ℕ} {a : E.K}
include h

theorem core_arithmetic_eq_lem_90 (ha : AlgOfSize g E.y a) : AlgOfSize (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem combinatorics_graph_eq_lem_22 (ha : AlgOfSize g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end CoreArithmeticNs1630

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
