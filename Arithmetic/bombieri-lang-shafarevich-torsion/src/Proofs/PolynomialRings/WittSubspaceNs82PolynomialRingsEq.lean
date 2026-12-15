import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1796

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1276 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    wittSubspaceDef_454 j (a * b) = wittSubspaceDef_454 j a * wittSubspaceDef_454 j b := by
  unfold wittSubspaceDef_454
  exact map_mul _ a b

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_38 {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    wittSubspaceDef_454 j a ∣ wittSubspaceDef_454 j b := by
  unfold wittSubspaceDef_454
  exact map_dvd _ h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_906 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (wittSubspaceDef_454 j a) := by
  unfold wittSubspaceDef_454
  exact h.map _

end PolynomialRingsNs1796

open PolynomialRingsNs1796 in
theorem polynomial_rings_eq_lem_4864 : PolynomialRingsNs1796 := by
  intro hA K _ j G hG x hx
  have hinv : wittSubspaceDef_454 j (wittSubspaceDef_454 (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_step_hyp_16948 : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j G) = G := (hA K j G).2.2.2.2
  have hd : wittSubspaceDef_454 (-j) x * wittSubspaceDef_454 (-j) x ∣ G := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1276, ← h_step_hyp_16948]
    exact polynomial_rings_dvd_of_mvpoly_poly_lem_38 (-j) hx
  rw [← hinv]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_906 j (hG _ hd)

end Arithmetic2.WittSubspaceNs82
