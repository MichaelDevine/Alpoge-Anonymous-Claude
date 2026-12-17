module
public import Proofs.NumberField.NumberFieldMvpolyMatrix105

public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem coeff_sum_eq_of_mvpoly_lem_79 (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffSumDef_11 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem le_of_mvpoly_lem_9 (p : MvPolynomial σ K) : 0 ≤ coeffSumDef_11 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem le_of_mvpoly_lem_117 (p : MvPolynomial σ K) : 0 ≤ mvpolyCoeffISupDef v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem coeff_le_of_mvpoly_lem_31 (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ mvpolyCoeffISupDef v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact le_of_mvpoly_lem_117 v p

private theorem le_of_mvpoly_coeff_lem_9 (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : mvpolyCoeffISupDef v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem aux_lem_20747 (μ : σ →₀ ℕ) (c : K) : coeffSumDef_11 v (monomial μ c) = v c := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_79 v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem aux_le_lem_4107 (p p' : MvPolynomial σ K) :
    coeffSumDef_11 v (p + p') ≤ coeffSumDef_11 v p + coeffSumDef_11 v p' := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_79 v _ support_add, coeff_sum_eq_of_mvpoly_lem_79 v p Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_79 v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem aux_le_lem_8748 (p p' : MvPolynomial σ K) :
    coeffSumDef_11 v (p * p') ≤ coeffSumDef_11 v p * coeffSumDef_11 v p' := by
  classical
  have aux_sym_8200 : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have aux_sym_6647 : coeffSumDef_11 v (0 : MvPolynomial σ K) = 0 := by simp [coeffSumDef_11]
  calc coeffSumDef_11 v (p * p')
      ≤ ∑ α ∈ p.support, coeffSumDef_11 v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [aux_sym_8200]; exact Finset.le_sum_of_subadditive _ aux_sym_6647.le (aux_le_lem_4107 v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ aux_sym_6647.le (aux_le_lem_4107 v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [aux_lem_20747, map_mul]
    _ = coeffSumDef_11 v p * coeffSumDef_11 v p' := by rw [coeffSumDef_11, coeffSumDef_11, Finset.sum_mul_sum]

private theorem le_of_mvpoly_lem_35 (aux_sym_6589 : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    mvpolyCoeffISupDef v (p * p') ≤ mvpolyCoeffISupDef v p * mvpolyCoeffISupDef v p' := by
  classical
  have hc := mul_nonneg (le_of_mvpoly_lem_117 v p) (le_of_mvpoly_lem_117 v p')
  refine le_of_mvpoly_coeff_lem_9 v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ mvpolyCoeffISupDef v p * mvpolyCoeffISupDef v p') ?_ ?_ ?_
  · exact fun a b ha hb => (aux_sym_6589 a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (coeff_le_of_mvpoly_lem_31 v p _) (coeff_le_of_mvpoly_lem_31 v p' _) (v.nonneg _) (le_of_mvpoly_lem_117 v p)

private theorem mvpoly_eq_lem_197 : coeffSumDef_11 v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, aux_lem_20747, map_one]

private theorem mvpoly_le_lem_276 : mvpolyCoeffISupDef v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine le_of_mvpoly_coeff_lem_9 v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem aux_lem_7045 : mvpolyFinsetProdDef_2 := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [mvpoly_eq_lem_197], fun _ => by simpa using mvpoly_le_lem_276 v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(aux_le_lem_8748 v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (le_of_mvpoly_lem_9 v _)), fun aux_sym_6589 => ?_⟩
    exact (le_of_mvpoly_lem_35 v aux_sym_6589 _ _).trans (mul_le_mul_of_nonneg_left (ih.2 aux_sym_6589) (le_of_mvpoly_lem_117 v _))

end aux_sym_5167.AuxNs409.AuxNs952
