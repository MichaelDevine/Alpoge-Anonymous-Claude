module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open MvPolynomial Finset

private lemma coeff_sum_eq_of_mvpoly_lem_81 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : aux_decl_250 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold aux_decl_250
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma mvpoly_eq_zero_lem_42 {σ : Type} : aux_decl_250 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [aux_decl_250]

private lemma le_of_mvpoly_lem_144 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    aux_decl_250 (P + Q) ≤ aux_decl_250 P + aux_decl_250 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_81 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_81 P _ subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_81 Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma sum_le_of_mvpoly_finset_lem_13 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    aux_decl_250 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, aux_decl_250 (P i) :=
  Finset.le_sum_of_subadditive aux_decl_250 mvpoly_eq_zero_lem_42.le le_of_mvpoly_lem_144 s P

private lemma mvpoly_eq_lem_101 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    aux_decl_250 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [aux_decl_250]
  · simp [aux_decl_250, support_monomial, hc, coeff_monomial]

private lemma le_of_mvpoly_lem_132 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    aux_decl_250 (P * Q) ≤ aux_decl_250 P * aux_decl_250 Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (sum_le_of_mvpoly_finset_lem_13 _ _).trans ?_
  calc ∑ a ∈ P.support, aux_decl_250 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_13 _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mvpoly_eq_lem_101, Int.natAbs_mul]
    _ = aux_decl_250 P * aux_decl_250 Q := by
        rw [aux_decl_250, aux_decl_250, Finset.sum_mul_sum]

private lemma le_of_mvpoly_lem_91 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    aux_decl_250 (rename f P) ≤ aux_decl_250 P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (sum_le_of_mvpoly_finset_lem_13 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mvpoly_eq_lem_101]

theorem aux_lem_7661 : aux_decl_949 := by
  intro σ τ f
  refine ⟨fun ι s P => sum_le_of_mvpoly_finset_lem_13 s P, le_of_mvpoly_lem_132, le_of_mvpoly_lem_91 f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', mvpoly_eq_lem_101]
  · rw [X, mvpoly_eq_lem_101, Int.natAbs_one]

end AuxNs3019.AuxNs6114.AuxNs3397
