module
public import Proofs.NumberField.NumberFieldMvpolyComplex

@[expose] public section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open MvPolynomial

private lemma coeff_sum_eq_of_finset_lem_3 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mvpolyCoeffSumDef_22
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem aux_lem_16481 : mvpolyDef_262 := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeff_sum_eq_of_finset_lem_3 (P + Q) (MvPolynomial.support_add),
    coeff_sum_eq_of_finset_lem_3 P hP, coeff_sum_eq_of_finset_lem_3 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
