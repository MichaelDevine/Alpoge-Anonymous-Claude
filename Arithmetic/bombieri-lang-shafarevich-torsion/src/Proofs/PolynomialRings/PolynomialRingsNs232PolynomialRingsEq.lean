import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156
import Proofs.WittSubspace.WittSubspaceNs82WittWittSubspaceEq
import Proofs.PolynomialRings.WittSubspaceNs82PolySuppMem

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open MvPolynomial Arithmetic2.WittSubspaceNs82

namespace PolynomialRingsNs1356

theorem polynomial_rings_eq_of_mvpoly_poly_lem_776 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end PolynomialRingsNs1356

open PolynomialRingsNs1356 in
theorem polynomial_rings_eq_lem_7088 : PolynomialRingsNs1356 := by
  intro F _ _ p _ σ q G h_step_hyp_61374 u w hq hG hrel hg hΔ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : coeffSumDef_4 (map σ G) 0 1 = σ (eval ![0, 1] G) := polynomial_rings_eq_of_mvpoly_poly_lem_776 σ G
  have mvpoly_poly_coeff_eq_lem_106 : u.map σ * polyMvpolyPolyDef_2 (map σ G) + w.map σ * Polynomial.derivative (polyMvpolyPolyDef_2 (map σ G)) =
      Polynomial.C (σ h_step_hyp_61374) := by
    rw [PolynomialRingsNs1514.polynomial_rings_eq_of_mvpoly_poly_lem_720, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_subspace_eq_lem_310 p q (map σ G) hq (hG.map σ) (matrix_linear_eq_of_mvpoly_poly_lem_12 ▸ hg) (σ h_step_hyp_61374) (u.map σ) (w.map σ) hΔ mvpoly_poly_coeff_eq_lem_106
  exact ⟨θ, hinj, by rw [hfac, matrix_linear_eq_of_mvpoly_poly_lem_12]; rfl⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
