module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 Real

private theorem combinatorics_graph_lt_lem_670 (A B : ℤ) : 0 < IsProdLePred24 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem core_arithmetic_eq_lem_22842 : IsCoreArithmeticEqPred294 := by
  intro h_step_hyp_26672 h_step_hyp_12938 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, h_mem_hyp_2866, -, hcard⟩ := h_step_hyp_26672 f X Y hX hY A B htail
  set N := IsProdLePred24 A' B'
  have hN := combinatorics_graph_lt_lem_670 A' B'
  have h_eq_hyp_2828 : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := h_mem_hyp_2866
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ coreArithmeticDef_2496 n * X ^ (1 / ((n : ℝ) + 1)) :=
    (h_step_hyp_12938 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (IsProdLePred24 A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (coreArithmeticDef_2496 n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end Corollaries.ConductorCount
