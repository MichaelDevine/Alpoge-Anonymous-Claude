module
public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472

public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem coeff_sum_mem_of_mvpoly_poly_lem_72 (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    mvpolyPolySuppDef_64 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem mvpoly_poly_le_lem_22 (p : MvPolynomial σ K) : 0 ≤ mvpolyPolySuppDef_64 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem mvpoly_poly_coeff_le_lem_104 (p : MvPolynomial σ K) : 0 ≤ suppCoeffMvpolyDef v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem supp_coeff_le_of_mvpoly_poly_lem_82 (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ suppCoeffMvpolyDef v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact mvpoly_poly_coeff_le_lem_104 v p

private theorem polynomial_rings_le_of_mvpoly_poly_lem_110 (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : suppCoeffMvpolyDef v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem mvpoly_poly_supp_eq_zero_lem_20 (μ : σ →₀ ℕ) (c : K) : mvpolyPolySuppDef_64 v (monomial μ c) = v c := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_72 v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 (p p' : MvPolynomial σ K) :
    mvpolyPolySuppDef_64 v (p + p') ≤ mvpolyPolySuppDef_64 v p + mvpolyPolySuppDef_64 v p' := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_72 v _ support_add, coeff_sum_mem_of_mvpoly_poly_lem_72 v p Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_72 v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem polynomial_rings_le_of_mvpoly_poly_lem_154 (p p' : MvPolynomial σ K) :
    mvpolyPolySuppDef_64 v (p * p') ≤ mvpolyPolySuppDef_64 v p * mvpolyPolySuppDef_64 v p' := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have witt_subspace_eq_zero_lem_174 : mvpolyPolySuppDef_64 v (0 : MvPolynomial σ K) = 0 := by simp [mvpolyPolySuppDef_64]
  calc mvpolyPolySuppDef_64 v (p * p')
      ≤ ∑ α ∈ p.support, mvpolyPolySuppDef_64 v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [mvpoly_poly_tot_deg_le_lem_206]; exact Finset.le_sum_of_subadditive _ witt_subspace_eq_zero_lem_174.le (abelian_heights_le_of_mvpoly_poly_lem_14 v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ witt_subspace_eq_zero_lem_174.le (abelian_heights_le_of_mvpoly_poly_lem_14 v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [mvpoly_poly_supp_eq_zero_lem_20, map_mul]
    _ = mvpolyPolySuppDef_64 v p * mvpolyPolySuppDef_64 v p' := by rw [mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul_sum]

private theorem polynomial_rings_le_of_mvpoly_poly_lem_32 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    suppCoeffMvpolyDef v (p * p') ≤ suppCoeffMvpolyDef v p * suppCoeffMvpolyDef v p' := by
  classical
  have hc := mul_nonneg (mvpoly_poly_coeff_le_lem_104 v p) (mvpoly_poly_coeff_le_lem_104 v p')
  refine polynomial_rings_le_of_mvpoly_poly_lem_110 v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ suppCoeffMvpolyDef v p * suppCoeffMvpolyDef v p') ?_ ?_ ?_
  · exact fun a b ha hb => (core_arithmetic_eq_lem_15176 a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (supp_coeff_le_of_mvpoly_poly_lem_82 v p _) (supp_coeff_le_of_mvpoly_poly_lem_82 v p' _) (v.nonneg _) (mvpoly_poly_coeff_le_lem_104 v p)

private theorem mvpoly_poly_sum_le_lem_14 : mvpolyPolySuppDef_64 v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_eq_zero_lem_20, map_one]

private theorem mvpoly_poly_coeff_le_lem_122 : suppCoeffMvpolyDef v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine polynomial_rings_le_of_mvpoly_poly_lem_110 v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem abs_eq_lem_354 : MvpolyPolyProdStruct := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [mvpoly_poly_sum_le_lem_14], fun _ => by simpa using mvpoly_poly_coeff_le_lem_122 v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(polynomial_rings_le_of_mvpoly_poly_lem_154 v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (mvpoly_poly_le_lem_22 v _)), fun core_arithmetic_eq_lem_15176 => ?_⟩
    exact (polynomial_rings_le_of_mvpoly_poly_lem_32 v core_arithmetic_eq_lem_15176 _ _).trans (mul_le_mul_of_nonneg_left (ih.2 core_arithmetic_eq_lem_15176) (mvpoly_poly_coeff_le_lem_104 v _))

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
