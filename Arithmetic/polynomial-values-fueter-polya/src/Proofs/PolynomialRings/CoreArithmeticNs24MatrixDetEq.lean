module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial

namespace PolynomialRingsNs824

theorem matrix_det_eq_of_mvpoly_poly_lem_32 {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end PolynomialRingsNs824

theorem polynomial_rings_eq_lem_4592 : IsMvpolyPolyMatrixNeZeroPred12 := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx diff_det_eq_of_matrix_lem_6 h0
  apply diff_det_eq_of_matrix_lem_6
  rw [← PolynomialRingsNs824.matrix_det_eq_of_mvpoly_poly_lem_32] at h0 ⊢
  exact hx _ h0

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
