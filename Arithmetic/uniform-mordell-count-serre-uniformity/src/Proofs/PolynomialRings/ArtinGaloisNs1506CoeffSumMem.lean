module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open MvPolynomial Finset

private lemma coeff_sum_mem_of_mvpoly_poly_lem_78 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : computable_eq_lem_26 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold computable_eq_lem_26
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma mvpoly_poly_eq_zero_lem_188 {σ : Type} : computable_eq_lem_26 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [computable_eq_lem_26]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_158 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    computable_eq_lem_26 (P + Q) ≤ computable_eq_lem_26 P + computable_eq_lem_26 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_78 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_78 P _ subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_78 Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma sum_le_of_mvpoly_poly_lem_48 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    computable_eq_lem_26 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, computable_eq_lem_26 (P i) :=
  Finset.le_sum_of_subadditive computable_eq_lem_26 mvpoly_poly_eq_zero_lem_188.le polynomial_rings_le_of_mvpoly_poly_lem_158 s P

private lemma mvpoly_poly_eq_lem_1200 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    computable_eq_lem_26 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [computable_eq_lem_26]
  · simp [computable_eq_lem_26, support_monomial, hc, coeff_monomial]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_140 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    computable_eq_lem_26 (P * Q) ≤ computable_eq_lem_26 P * computable_eq_lem_26 Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (sum_le_of_mvpoly_poly_lem_48 _ _).trans ?_
  calc ∑ a ∈ P.support, computable_eq_lem_26 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_48 _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mvpoly_poly_eq_lem_1200, Int.natAbs_mul]
    _ = computable_eq_lem_26 P * computable_eq_lem_26 Q := by
        rw [computable_eq_lem_26, computable_eq_lem_26, Finset.sum_mul_sum]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_84 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    computable_eq_lem_26 (rename f P) ≤ computable_eq_lem_26 P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (sum_le_of_mvpoly_poly_lem_48 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvpoly_poly_eq_lem_1200]

theorem polynomial_rings_eq_lem_1638 : PrimePrimeStruct8 := by
  intro σ τ f
  refine ⟨fun ι s P => sum_le_of_mvpoly_poly_lem_48 s P, polynomial_rings_le_of_mvpoly_poly_lem_140, polynomial_rings_le_of_mvpoly_poly_lem_84 f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', mvpoly_poly_eq_lem_1200]
  · rw [X, mvpoly_poly_eq_lem_1200, Int.natAbs_one]

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
