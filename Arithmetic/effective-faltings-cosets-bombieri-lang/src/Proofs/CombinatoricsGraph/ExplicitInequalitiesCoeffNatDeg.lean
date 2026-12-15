module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

namespace CombinatoricsGraphNs970

theorem coeff_nat_deg_sum_le_lem_14 (f : ℤ[X]) {H m X : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hm : 1 ≤ m) (h_eq_hyp_2828 : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤ (f.natDegree + 1) * H * X ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (m : ℤ) ^ i).natAbs
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * X ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ H := by
            have h := hH i
            rw [← Int.natCast_natAbs] at h
            exact_mod_cast h
          exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left h_eq_hyp_2828 i).trans
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = (f.natDegree + 1) * H * X ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem combinatorics_graph_le_lem_98 {A Y t : ℝ} (hA : 1 ≤ A) (hY : 0 ≤ Y) (core_arithmetic_eq_lem_1284 : t ≤ 1) :
    (A * Y) ^ t ≤ A * Y ^ t := by
  rw [Real.mul_rpow (by linarith) hY]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
  calc A ^ t ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA core_arithmetic_eq_lem_1284
    _ = A := Real.rpow_one A

end CombinatoricsGraphNs970

open CombinatoricsGraphNs970 in
theorem combinatorics_graph_eq_lem_5770 (hO : CombinatoricsGraphNs808) : CombinatoricsGraphNs970 := by
  intro f H N hr hN hH m X hm h_eq_hyp_2828 h0
  set r := f.natDegree with h_step_hyp_7974
  set n := (f.eval ((m : ℕ) : ℤ)).natAbs with h_step_hyp_57984
  have hn : 1 ≤ n := Int.natAbs_pos.mpr h0
  have hM : 1 ≤ 4 * r * N := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) hr) hN
    omega
  have h_eq_hyp_4800 := hO 2 (4 * r * N) n hM hn
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h_le_hyp_11796 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_lt_hyp_276 : (((4 * r * N : ℕ) : ℝ)) = 4 * r * N := by push_cast; ring
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 1 / ((4 * r * N : ℕ) : ℝ) := by positivity
  have core_arithmetic_eq_lem_1284 : 1 / ((4 * r * N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hM
  have hle : (n : ℝ) ≤ ((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r := by
    have h := coeff_nat_deg_sum_le_lem_14 f hH hm h_eq_hyp_2828
    have h' : (n : ℝ) ≤ ((r + 1 : ℝ) * H) * (X : ℝ) ^ r := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : (1 : ℝ) ≤ (r + 1 : ℝ) * (H + 1) := by
    have h1 : (1 : ℝ) ≤ r + 1 := by linarith
    have h2 : (1 : ℝ) ≤ H + 1 := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith
    nlinarith
  have matrix_linear_eq_lem_5150 : ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) = (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, h_lt_hyp_276]
    congr 1
    field_simp
  have hC : (0 : ℝ) ≤ (coreArithmeticDef_2496 2 (4 * r * N) : ℝ) := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n.primeFactors.card
        ≤ (coreArithmeticDef_2496 2 (4 * r * N) : ℝ) * (n : ℝ) ^ (1 / ((4 * r * N : ℕ) : ℝ)) := by
          simpa using h_eq_hyp_4800
    _ ≤ (coreArithmeticDef_2496 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle matrix_linear_exists_lem_1318) hC
    _ ≤ (coreArithmeticDef_2496 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_98 hA (by positivity) core_arithmetic_eq_lem_1284) hC
    _ = (coreArithmeticDef_128 r H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
          rw [matrix_linear_eq_lem_5150, coreArithmeticDef_128]
          push_cast
          ring

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
