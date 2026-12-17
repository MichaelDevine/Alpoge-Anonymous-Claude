module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Real

private theorem aux_lt_lem_1094 (A B : ℤ) : 0 < aux_sym_9248 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem aux_lem_29528 : auxDef_1552 := by
  intro h_step_23599 h_step_11417 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, h_step_37235, -, hcard⟩ := h_step_23599 f X Y hX hY A B htail
  set N := aux_sym_9248 A' B'
  have hN := aux_lt_lem_1094 A' B'
  have h_step_16289 : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := h_step_37235
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ auxDef_12130 n * X ^ (1 / ((n : ℝ) + 1)) :=
    (h_step_11417 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (aux_sym_9248 A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (auxDef_12130 n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end AuxNs3019.AuxNs531
