import Mathlib

open Polynomial Finset

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.CombinatoricsGraphNs202

def IsPolyCoeffSumLtPred2 (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem coeff_sum_mem_of_poly_lem_6 (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, IsPolyCoeffSumLtPred2 p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [IsPolyCoeffSumLtPred2, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have abs_exists_lem_270 : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h_lt_hyp_1820 : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, h_lt_hyp_1820]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_mem_of_poly_nat_deg_lem {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, IsPolyCoeffSumLtPred2 p d j r * s ^ j = p.eval s - p.eval r := by
  rw [coeff_sum_mem_of_poly_lem_6, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem deriv_sum_mem_of_poly_nat_deg_lem {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, IsPolyCoeffSumLtPred2 p d j r * r ^ j = p.derivative.eval r := by
  rw [coeff_sum_mem_of_poly_lem_6, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h_abs_hyp_36 : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem deriv_sum_mem_of_poly_nat_deg_lem_2 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (coeff_ne_zero_of_val_lem : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * IsPolyCoeffSumLtPred2 p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h_mem_hyp_3808 : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots coeff_ne_zero_of_val_lem).mpr hs)
  rw [Finset.sum_eq_single_of_mem s h_mem_hyp_3808, deriv_sum_mem_of_poly_nat_deg_lem hp]
  intro r hr hrs
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : p.IsRoot r := (mem_roots coeff_ne_zero_of_val_lem).mp (Multiset.mem_toFinset.mp hr)
  have witt_subspace_eq_zero_lem_174 := sum_mem_of_poly_nat_deg_lem hp r s
  rw [hs.eq_zero, witt_subspace_prop_of_mvpoly_poly_lem_138.eq_zero, sub_zero] at witt_subspace_eq_zero_lem_174
  rw [(mul_eq_zero.mp witt_subspace_eq_zero_lem_174).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.CombinatoricsGraphNs202
