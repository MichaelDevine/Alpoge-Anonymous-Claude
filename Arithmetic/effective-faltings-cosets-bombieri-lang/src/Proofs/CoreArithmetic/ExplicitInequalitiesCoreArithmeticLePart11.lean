module
public import Proofs.CoreArithmetic.ExplicitInequalitiesPrimeInjProd
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1844CombinatoricsGraphIff

@[expose] public section

noncomputable section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open CombinatoricsGraphNs732

namespace CoreArithmeticNs838

theorem core_arithmetic_le_lem_2128 (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ coreArithmeticDef_1364 c k := by
  unfold coreArithmeticDef_1364
  omega

theorem core_arithmetic_le_lem_3360 (k : ℕ) : 10 ≤ coreArithmeticDef_2780 k := by
  unfold coreArithmeticDef_2780
  omega

theorem core_arithmetic_le_lem_2412 (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (coreArithmeticDef_566 k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (coreArithmeticDef_2780 k : ℝ) ^ k := by positivity
  unfold coreArithmeticDef_566
  push_cast
  rw [h]
  linarith

theorem core_arithmetic_le_lem_4014 (k : ℕ) : 2 * (coreArithmeticDef_2780 k : ℝ) ^ k ≤ (coreArithmeticDef_566 k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold coreArithmeticDef_566
  push_cast
  linarith

end CoreArithmeticNs838

open CoreArithmeticNs838 in
theorem core_arithmetic_le_lem_4466 : CoreArithmeticNs838 := by
  intro c hB h_step_hyp_52782 h_step_hyp_24468 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (core_arithmetic_le_lem_2128 c k).trans hx
  rw [card_ncard_abs_le_lem]
  have h_lt_hyp_462 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have h_eq_hyp_8984 : (0 : ℝ) ≤ x := by positivity
  by_cases h_ne_hyp_304 : coreArithmeticDef_2780 k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          combinatorics_graph_prop_of_prime_inj_lem_2 h_step_hyp_52782 h_step_hyp_24468 hInv k (coreArithmeticDef_1364 c k) (coreArithmeticDef_2780 k) (hB k hk) x t hx hx1
            h_ne_hyp_304 ((core_arithmetic_le_lem_3360 k).trans h_ne_hyp_304)
      _ ≤ _ := by gcongr; exact core_arithmetic_le_lem_2412 k
  · have hc : ((IsCombinatoricsGraphIffPred30 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast card_le_lem_1038 x t hx1
    have abs_exists_of_submodule_lem_2 : (t : ℝ) ^ k ≤ (coreArithmeticDef_2780 k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ coreArithmeticDef_2780 k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (coreArithmeticDef_2780 k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ h_lt_hyp_462]
          nlinarith
      _ ≤ _ := by gcongr; exact core_arithmetic_le_lem_4014 k

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
