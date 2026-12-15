module
public import Proofs.PolynomialRings.Sized2MvpolyPolyStruct320

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open MvPolynomial

namespace PolynomialRingsNs1594

private lemma coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold IsMvpolyPolySuppLePred22
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (P + Q) (MvPolynomial.support_add),
    coeff_abs_mem_of_mvpoly_poly_lem_2 P hP, coeff_abs_mem_of_mvpoly_poly_lem_2 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma sum_le_of_mvpoly_poly_lem_34 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private lemma abs_le_lem_2406 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    IsMvpolyPolySuppLePred22 (monomial m c) ≤ c.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end PolynomialRingsNs1594

open PolynomialRingsNs1594 in
theorem supp_coeff_sum_mem_lem_44 : PolynomialRingsNs1594 := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, IsMvpolyPolySuppLePred22 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact abs_le_lem_2406 _ _
    _ = IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
        rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
