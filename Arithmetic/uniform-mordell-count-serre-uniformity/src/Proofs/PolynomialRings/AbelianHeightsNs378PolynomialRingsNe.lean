module
public import Proofs.CoreArithmetic.AbelianHeightsNs378NatDegStruct28

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Module Corollaries.Curves

private theorem polynomial_rings_ne_of_nat_deg_lem {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem irred_prop_of_nat_deg_lem {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact polynomial_rings_ne_of_nat_deg_lem hf hd hg

private theorem polynomial_rings_prop_of_nat_deg_lem_4 {f : ℚ[X]} (hf : f.natDegree = 6) :
    DegreeLe (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem abs_eq_zero_lem_136 (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = absPolyDef 2 f := by
  ext p
  simp [absPolyDef, sub_eq_zero, evalEval_C]

theorem nat_deg_lt_lem_8 : IsCoreArithmeticEqPred2276 := by
  intro h_step_hyp_54146 h_step_hyp_4338 G h_step_hyp_51610 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := h_step_hyp_54146 ℚ (X ^ 2 - C f) (irred_prop_of_nat_deg_lem hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := h_step_hyp_4338 ℚ K f t y hsq hf hm
  have h := h_step_hyp_51610 6 ℚ K (X ^ 2 - C f) t y hc hg hm (polynomial_rings_prop_of_nat_deg_lem_4 hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [abs_eq_zero_lem_136, finrank_self] at h

end Corollaries.AbelianHeightsNs378
