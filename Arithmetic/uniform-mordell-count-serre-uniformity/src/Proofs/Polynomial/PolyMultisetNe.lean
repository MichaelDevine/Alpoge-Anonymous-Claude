module
public import Proofs.Polynomial.PolyAeval3

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open Polynomial Module AuxNs3019.AuxNs6255

private theorem ne_of_poly_lem {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem poly_lem_6 {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact ne_of_poly_lem hf hd hg

private theorem poly_lem_131 {f : ℚ[X]} (hf : f.natDegree = 6) :
    auxDef_682 (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem poly_eq_zero_lem_8 (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = polyEvalDef_22 2 f := by
  ext p
  simp [polyEvalDef_22, sub_eq_zero, evalEval_C]

theorem aux_lem_5989 : auxDef_10729 := by
  intro h_step_47929 h_step_3812 G h_step_45702 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := h_step_47929 ℚ (X ^ 2 - C f) (poly_lem_6 hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := h_step_3812 ℚ K f t y hsq hf hm
  have h := h_step_45702 6 ℚ K (X ^ 2 - C f) t y hc hg hm (poly_lem_131 hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [poly_eq_zero_lem_8, finrank_self] at h

end AuxNs3019.AuxNs4487
