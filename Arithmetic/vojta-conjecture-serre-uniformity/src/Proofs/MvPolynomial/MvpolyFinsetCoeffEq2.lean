module
public import Proofs.NumberField.NumberFieldMvpolyComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open MvPolynomial

namespace AuxNs4723

private lemma coeff_sum_eq_of_finset_lem_3 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mvpolyCoeffSumDef_22
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeff_sum_eq_of_finset_lem_3 (P + Q) (MvPolynomial.support_add),
    coeff_sum_eq_of_finset_lem_3 P hP, coeff_sum_eq_of_finset_lem_3 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private lemma aux_le_lem_10512 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m c) ≤ c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end AuxNs4723

open AuxNs4723 in
theorem aux_lem_26199 : AuxNs4723 := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact aux_le_lem_10512 _ _
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
