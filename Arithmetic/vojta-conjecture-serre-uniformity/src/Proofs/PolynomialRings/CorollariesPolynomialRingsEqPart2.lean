module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesMvpolyPolyEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart14
public import Proofs.PolynomialRings.CorollariesMvpolyPolyLe
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart10

@[expose] public section

namespace Corollaries

open scoped NNReal

theorem polynomial_rings_eq_lem_6336 : MvpolyPolyCoeffStruct14 := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint IsPolyCoeffNatDegLePred6 hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with h_step_hyp_7974
  have hr1 : r ≤ 1 := core_arithmetic_le_lem_2324 e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from core_arithmetic_le_lem_5458 e he (fun j => v (x j - x₀ j)) k
  have matrix_linear_eq_lem_7668 : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have h_finrank_le_hyp_42 : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine core_arithmetic_le_of_poly_coeff_lem v _ (r ^ μ₀) y matrix_linear_eq_lem_7668 (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, h_finrank_le_hyp_42, ← pow_mul]
  have h_coeff_eq_hyp_48 := mvpoly_poly_eq_lem_1458 x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at h_coeff_eq_hyp_48
  rw [← h_coeff_eq_hyp_48]
  refine mvpoly_poly_le_lem_282 v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact IsPolyCoeffNatDegLePred6 i m hm

end Corollaries
