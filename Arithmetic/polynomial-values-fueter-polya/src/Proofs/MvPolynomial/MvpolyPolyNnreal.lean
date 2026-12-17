module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.MvPolynomial.MvpolyAevalEval3
public import Proofs.General.NnrealISupLe
public import Proofs.Valuation.ValuationMvpolyNnrealLe
public import Proofs.Valuation.ValuationPolyNnrealLe5

@[expose] public section

namespace AuxNs3019

open scoped NNReal

theorem aux_lem_28315 : valuationMvpolyPolyDef_2 := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint aux_sym_8921 hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with h_step_7004
  have hr1 : r ≤ 1 := i_sup_le_of_nnreal_lem e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from i_sup_le_of_nnreal_lem_2 e he (fun j => v (x j - x₀ j)) k
  have aux_sym_6094 : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have h_step_13311 : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine le_of_valuation_poly_lem_10 v _ (r ^ μ₀) y aux_sym_6094 (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, h_step_13311, ← pow_mul]
  have h_step_45126 := mvpoly_aeval_lem_40 x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at h_step_45126
  rw [← h_step_45126]
  refine mvpoly_eval_le_of_valuation_lem_3 v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact aux_sym_8921 i m hm

end AuxNs3019
