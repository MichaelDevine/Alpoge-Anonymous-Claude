import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1244

open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {R : Type} [CommRing R] [IsDomain R]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_2 (hK : IsMvpolyPolySumExistsPred2) {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩}
    (hP : IsCoeffExistsPred28 δ G X) {n : ℕ} {H : PolynomialRingsNs232 R} (hH : H.IsHomogeneous n) (IsPolyCoeffNatDegLePred6 : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra coeff_ne_zero_of_val_lem
  rw [degreeOf_mul_eq (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)] at IsPolyCoeffNatDegLePred6
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1244
