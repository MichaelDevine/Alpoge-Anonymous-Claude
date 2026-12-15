import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

namespace Arithmetic2.SearchHeights

namespace WittSubspaceNs264

open MvPolynomial Finset

variable {K : Type} [Field K]

theorem sum_le_lem_1386 {m m' : Fin 1 →₀ ℕ} (h : m 0 = m' 0) : m = m' :=
  Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; exact h

theorem sum_le_lem_1228 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem supp_coeff_mem_of_mvpoly_poly_lem_156 (H : MvPolynomial (Fin 1) ℤ) (α : K) :
    aeval (fun _ => α) H = ∑ m ∈ H.support, (H.coeff m : K) * α ^ (m 0) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  simp

variable [CharZero K] (H : MvPolynomial (Fin 1) ℤ) (α : K) (witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval (fun _ => α) H = 0)
  {m : Fin 1 →₀ ℕ} (hm : m ∈ H.support) (hmax : ∀ m' ∈ H.support, m' 0 ≤ m 0)
include witt_subspace_prop_of_mvpoly_poly_lem_138 hm hmax

omit [CharZero K] hmax in
theorem polynomial_rings_prop_of_matrix_det_lem_8 :
    (H.coeff m : K) * α ^ (m 0) = -∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_156, ← Finset.add_sum_erase _ _ hm] at witt_subspace_prop_of_mvpoly_poly_lem_138
  exact eq_neg_of_add_eq_zero_left witt_subspace_prop_of_mvpoly_poly_lem_138

omit witt_subspace_prop_of_mvpoly_poly_lem_138 hm in
theorem polynomial_rings_lt_of_supp_lem {m' : Fin 1 →₀ ℕ} (h : m' ∈ H.support.erase m) : m' 0 < m 0 :=
  lt_of_le_of_ne (hmax m' (Finset.mem_of_mem_erase h)) fun e =>
    Finset.ne_of_mem_erase h (sum_le_lem_1386 e)

theorem matrix_linear_lt_lem_2 : 0 < m 0 := by
  by_contra h0
  have hz : ∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) = 0 :=
    Finset.sum_eq_zero fun m' h => absurd (polynomial_rings_lt_of_supp_lem H hmax h) (by omega)
  have := polynomial_rings_prop_of_matrix_det_lem_8 H α witt_subspace_prop_of_mvpoly_poly_lem_138 hm
  rw [hz, neg_zero, show m 0 = 0 by omega, pow_zero, mul_one, Int.cast_eq_zero] at this
  exact (MvPolynomial.mem_support_iff.1 hm) this

theorem supp_coeff_abs_le_lem_2 (v : AbsoluteValue K ℝ) (core_arithmetic_eq_lem_15176 : ∀ z : ℤ, v z = |(z : ℝ)|) :
    |(H.coeff m : ℝ)| * max (v α) 1 ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| := by
  have hc : |(H.coeff m : ℝ)| ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| :=
    Finset.single_le_sum (f := fun m' => |(H.coeff m' : ℝ)|) (fun _ _ => abs_nonneg _) hm
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hc
  rw [max_eq_left h.le]
  have hpos := matrix_linear_lt_lem_2 H α witt_subspace_prop_of_mvpoly_poly_lem_138 hm hmax
  have key : |(H.coeff m : ℝ)| * v α ^ (m 0) ≤
      (∑ m' ∈ H.support, |(H.coeff m' : ℝ)| - |(H.coeff m : ℝ)|) * v α ^ (m 0 - 1) := by
    have e := congrArg v (polynomial_rings_prop_of_matrix_det_lem_8 H α witt_subspace_prop_of_mvpoly_poly_lem_138 hm)
    rw [map_mul, map_pow, core_arithmetic_eq_lem_15176, AbsoluteValue.map_neg] at e
    rw [e, ← Finset.sum_erase_eq_sub hm, Finset.sum_mul]
    refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun m' h' => ?_)
    rw [map_mul, map_pow, core_arithmetic_eq_lem_15176]
    have := polynomial_rings_lt_of_supp_lem H hmax h'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (abs_nonneg _)
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  have := le_of_mul_le_mul_right (calc
    (|(H.coeff m : ℝ)| * v α) * v α ^ (m 0 - 1) = |(H.coeff m : ℝ)| * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ _ := key) hT
  linarith [abs_nonneg (H.coeff m : ℝ)]

theorem coeff_le_lem_136 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (core_arithmetic_eq_lem_15176 : ∀ z : ℤ, v z ≤ 1) : v (H.coeff m : K) * max (v α) 1 ≤ 1 := by
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact core_arithmetic_eq_lem_15176 _
  rw [max_eq_left h.le]
  have hpos := matrix_linear_lt_lem_2 H α witt_subspace_prop_of_mvpoly_poly_lem_138 hm hmax
  have key : v (H.coeff m : K) * v α ^ (m 0) ≤ v α ^ (m 0 - 1) := by
    have e := congrArg v (polynomial_rings_prop_of_matrix_det_lem_8 H α witt_subspace_prop_of_mvpoly_poly_lem_138 hm)
    rw [map_mul, map_pow, AbsoluteValue.map_neg] at e
    rw [e]
    refine sum_le_lem_1228 v hna _ _ (pow_nonneg (v.nonneg _) _) fun m' h' => ?_
    rw [map_mul, map_pow]
    have := polynomial_rings_lt_of_supp_lem H hmax h'
    calc v (H.coeff m' : K) * v α ^ (m' 0) ≤ 1 * v α ^ (m 0 - 1) :=
          mul_le_mul (core_arithmetic_eq_lem_15176 _) (pow_le_pow_right₀ h.le (by omega)) (pow_nonneg (v.nonneg _) _) zero_le_one
      _ = v α ^ (m 0 - 1) := one_mul _
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  exact le_of_mul_le_mul_right (calc
    (v (H.coeff m : K) * v α) * v α ^ (m 0 - 1) = v (H.coeff m : K) * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ v α ^ (m 0 - 1) := key
    _ = 1 * v α ^ (m 0 - 1) := (one_mul _).symm) hT

end WittSubspaceNs264

end Arithmetic2.SearchHeights
