module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Valuation.ValuationMvpolyPoly10
public import Proofs.Valuation.ValuationMvpolyPolyLe10

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial
open scoped NNReal

theorem le_of_valuation_mvpoly_lem_3 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (aux_sym_8976 : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (aux_sym_2075 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyRingHomDef_7 (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (mvpolyPolyRingHomDef_7 (RingHom.id K) Q a).Monic := hQ.map _
  have aux_sym_8921 : (mvpolyPolyRingHomDef_7 (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine le_of_valuation_poly_lem_16 v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => aux_sym_8921 ▸ aux_sym_2075 i) (fun i m => ?_) y hy
  have h := mvpoly_poly_le_of_valuation_lem_3 v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (aux_sym_8976 i) ha m
  have aux_sym_4200 : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [aux_sym_8921, ← aux_sym_4200]
  simpa only [mvpolyPolyRingHomDef_7, coeff_map] using h

end AuxNs3019.AuxNs273
