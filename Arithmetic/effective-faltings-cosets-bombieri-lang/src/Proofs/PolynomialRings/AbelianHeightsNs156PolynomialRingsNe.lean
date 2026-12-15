module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.PolynomialRings.CorollariesAbsEq1292

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial CombinatoricsGraphPointsNs WittSubspaceNs82

theorem polynomial_rings_ne_zero_lem_76 : AbelianHeightsStruct14 := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := coprime_prop_lem_24 f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 0) = Polynomial.C β * polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_1040, mvpolyPolyDef_956, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.mvpolyPolyMvpolyDef_16 i 1) = 0 := by
    rw [← coeff_eq_of_mvpoly_poly_lem_112 (abs_eq_lem_294 f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.mvpolyPolyMvpolyDef_16 i 0) = 0 := by
    rw [← coeff_eq_of_mvpoly_poly_lem_112 (abs_eq_lem_294 f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.abs_ne_zero_lem_134 hx i
  rw [abs_eq_lem_1292]
  funext e
  fin_cases e <;> simp [h0, h1]

end Corollaries.AbelianHeightsNs156
