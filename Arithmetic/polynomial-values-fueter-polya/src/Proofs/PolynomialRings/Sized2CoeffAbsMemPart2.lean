module
public import Proofs.PolynomialRings.Sized2MvpolyPolyStruct320

@[expose] public section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open MvPolynomial

private lemma coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold IsMvpolyPolySuppLePred22
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem supp_subset_lem_44 : MvpolyPolyStruct320 := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (P + Q) (MvPolynomial.support_add),
    coeff_abs_mem_of_mvpoly_poly_lem_2 P hP, coeff_abs_mem_of_mvpoly_poly_lem_2 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
