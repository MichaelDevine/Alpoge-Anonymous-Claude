module

public import Proofs.Polynomial.PolyPowerSeriesPrime

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial

namespace AuxNs1092

variable {L : Type} [Field L]

theorem eq_of_power_series_coeff_lem_2 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end AuxNs1092

open AuxNs1092 in
theorem aux_lem_20543 : AuxNs1092 := by
  intro L _ P y hP hunit aux_sym_5102 hy
  by_contra h0
  set m := y.order.toNat
  have h_step_50446 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_step_50446, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_step_25630 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := eq_of_power_series_coeff_lem_2 (h_step_25630 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_step_50446 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk aux_sym_8036
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm aux_sym_8036)
      apply PowerSeries.coeff_of_lt_order
      rw [eq_of_power_series_coeff_lem_2 (h_step_25630 k hk) h_step_50446 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [aux_sym_5102, map_zero] at key
  exact key rfl

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
