import Mathlib

open Polynomial Finset

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs5818.PolyComplexNs4

def polyComplexFinsetDef_5 (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem finset_coeff_mem_of_poly_lem_2 (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, polyComplexFinsetDef_5 p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [polyComplexFinsetDef_5, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have aux_sym_5302 : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h_step_44008 : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, h_step_44008]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem finset_eval_eq_of_poly_lem_2 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, polyComplexFinsetDef_5 p d j r * s ^ j = p.eval s - p.eval r := by
  rw [finset_coeff_mem_of_poly_lem_2, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem finset_eval_eq_of_poly_lem {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, polyComplexFinsetDef_5 p d j r * r ^ j = p.derivative.eval r := by
  rw [finset_coeff_mem_of_poly_lem_2, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h_step_12338 : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl h_step_12338, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem finset_eval_mem_of_poly_lem_2 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (aux_sym_8036 : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * polyComplexFinsetDef_5 p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h_step_48857 : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots aux_sym_8036).mpr hs)
  rw [Finset.sum_eq_single_of_mem s h_step_48857, finset_eval_eq_of_poly_lem hp]
  intro r hr hrs
  have aux_sym_5102 : p.IsRoot r := (mem_roots aux_sym_8036).mp (Multiset.mem_toFinset.mp hr)
  have aux_sym_6647 := finset_eval_eq_of_poly_lem_2 hp r s
  rw [hs.eq_zero, aux_sym_5102.eq_zero, sub_zero] at aux_sym_6647
  rw [(mul_eq_zero.mp aux_sym_6647).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs5818.PolyComplexNs4
