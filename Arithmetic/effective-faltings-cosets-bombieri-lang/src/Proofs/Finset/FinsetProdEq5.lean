module
public import Proofs.Polynomial.PolyPrimeComputable
public import Proofs.Finset.FinsetProdLe4

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164 aux_sym_5167.AuxNs3164.AuxNs2033

namespace AuxNs4153

theorem aux_lem_9443 (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem aux_lt_lem_935 (m : ℕ) : 0 < aux_sym_9553 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end AuxNs4153

open AuxNs4153 in
theorem aux_lem_26751 : AuxNs4153 := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have h_step_3470 : x ≤ C * (aux_sym_9553 P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [aux_lem_9443] at this
  have h_step_12408 : (0 : ℝ) < aux_sym_9553 P := by exact_mod_cast aux_lt_lem_935 P
  have h_step_7688 : ((∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m : ℕ) : ℝ) * (aux_sym_9553 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast finset_prod_le_lem_4 hB hR n k
  have h_step_39703 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast prod_le_lem_45 n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_39703 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← aux_eq_lem_4679 (n : ℝ) aux_sym_1930 k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (aux_sym_9553 P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 h_step_3470 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), prodDef_55 m : ℕ) : ℝ) * (aux_sym_9553 P : ℝ) ^ 2 ≤
      ((auxDef_10871 c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (aux_sym_9553 P : ℝ) ^ 2 := by
    refine h_step_7688.trans (hP2.trans ?_)
    have : ((auxDef_10871 c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [auxDef_10871, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (aux_sym_9553 P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (aux_sym_9553 P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos h_step_12408 2)
  simpa using this

end aux_sym_5167.AuxNs3164.AuxNs3439
