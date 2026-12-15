module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586
public import Proofs.PolynomialRings.ConvexMeasureNs62PolynomialRingsLe

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial
open scoped NNReal

theorem polynomial_rings_prop_of_mvpoly_poly_lem_472 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (log_height_le_lem_26 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyDef_586 (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (coeffNatDegSumDef_4 (mvpolyPolyDef_586 (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (mvpolyPolyDef_586 (RingHom.id K) Q a).Monic := hQ.map _
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_586 (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine polynomial_rings_le_of_coeff_nat_deg_lem v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => IsPolyCoeffNatDegLePred6 ▸ log_height_le_lem_26 i) (fun i m => ?_) y hy
  have h := mvpoly_poly_prop_lem_272 v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (polynomial_rings_le_of_mvpoly_poly_lem_152 i) ha m
  have matrix_linear_eq_lem_5150 : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [IsPolyCoeffNatDegLePred6, ← matrix_linear_eq_lem_5150]
  simpa only [mvpolyPolyDef_586, coeff_map] using h

end Corollaries.ConvexMeasureNs62
