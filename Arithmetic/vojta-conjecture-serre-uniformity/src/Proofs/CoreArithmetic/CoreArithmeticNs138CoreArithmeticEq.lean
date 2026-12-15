module

public import Proofs.CoreArithmetic.CoreArithmeticNs138DefsCoeffEqZero

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open Polynomial

namespace CoreArithmeticNs572

variable {L : Type} [Field L]

theorem core_arithmetic_eq_of_coeff_lem_4 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end CoreArithmeticNs572

open CoreArithmeticNs572 in
theorem core_arithmetic_eq_lem_15892 : CoreArithmeticNs572 := by
  intro L _ P y hP hunit witt_subspace_prop_of_mvpoly_poly_lem_138 hy
  by_contra h0
  set m := y.order.toNat
  have h_step_hyp_56996 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_step_hyp_56996, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_eq_hyp_4464 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := core_arithmetic_eq_of_coeff_lem_4 (h_eq_hyp_4464 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_step_hyp_56996 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk coeff_ne_zero_of_val_lem
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm coeff_ne_zero_of_val_lem)
      apply PowerSeries.coeff_of_lt_order
      rw [core_arithmetic_eq_of_coeff_lem_4 (h_eq_hyp_4464 k hk) h_step_hyp_56996 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero] at key
  exact key rfl

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
