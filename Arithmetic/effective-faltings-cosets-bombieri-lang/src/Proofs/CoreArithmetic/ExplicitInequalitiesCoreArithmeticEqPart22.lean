module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdLe234

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844 Arithmetic2.CoreArithmeticNs1844.CoreArithmeticNs1130

namespace CoreArithmeticNs2432

theorem core_arithmetic_eq_lem_7336 (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem core_arithmetic_le_lem_4814 (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end CoreArithmeticNs2432

open CoreArithmeticNs2432 in
theorem core_arithmetic_eq_lem_20668 : CoreArithmeticNs2432 := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have h_integral_hyp_2 : x ≤ C * (naturalRadical P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [core_arithmetic_eq_lem_7336] at this
  have h_step_hyp_14068 : (0 : ℝ) < naturalRadical P := by exact_mod_cast core_arithmetic_le_lem_4814 P
  have h_eq_hyp_1326 : ((∏ m ∈ Finset.Ioc n (n + k), IsProdLePred20 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast prod_le_lem_234 hB hR n k
  have h_abs_le_hyp_186 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast prod_le_lem_188 n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h_abs_le_hyp_186 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← core_arithmetic_eq_lem_7182 (n : ℝ) core_arithmetic_le_lem_1142 k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (naturalRadical P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 h_integral_hyp_2 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), IsProdLePred20 m : ℕ) : ℝ) * (naturalRadical P : ℝ) ^ 2 ≤
      ((coreArithmeticDef_2262 c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (naturalRadical P : ℝ) ^ 2 := by
    refine h_eq_hyp_1326.trans (hP2.trans ?_)
    have : ((coreArithmeticDef_2262 c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [coreArithmeticDef_2262, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (naturalRadical P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (naturalRadical P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos h_step_hyp_14068 2)
  simpa using this

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
