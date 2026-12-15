module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph450

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open CombinatoricsGraphNs982 EisensteinSeries ModularForm

theorem coeff_eq_lem_926 : IsAbelianHeightsEqPred170 := by
  refine ⟨![fun q => IsSumLePred66 3 240 q ^ 3, fun q => IsSumLePred66 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (IsCoreArithmeticEqZeroPred30 3 240 ^ 3),
      fun n => PowerSeries.coeff n (IsCoreArithmeticEqZeroPred30 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact has_sum_coeff_eq_of_norm_lem (k := 3) (by norm_num) 240 3 hq
    · exact has_sum_coeff_eq_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change IsSumLePred66 3 240 _ ^ 3 = _ * IsSumLePred66 3 240 _ ^ 3
      rw [combinatorics_graph_eq_lem_468, combinatorics_graph_eq_lem_468, combinatorics_graph_eq_lem_4804 E₄ γ τ]
      ring
    · change IsSumLePred66 5 (-504) _ ^ 2 = _ * IsSumLePred66 5 (-504) _ ^ 2
      rw [combinatorics_graph_eq_lem_1578, combinatorics_graph_eq_lem_1578, combinatorics_graph_eq_lem_4804 E₆ γ τ]
      ring
  · intro i Y hY h_le_hyp_11368 q hq
    fin_cases i
    · refine (norm_abs_le_lem_44 (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY h_le_hyp_11368
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold abelianHeightsDef_50
      push_cast
      norm_num [Nat.factorial]
    · refine (norm_abs_le_lem_44 (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY h_le_hyp_11368
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold abelianHeightsDef_50
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine norm_abs_sum_eq_zero_lem (u0 := fun q => IsSumLePred66 3 240 q ^ 3)
      (u1 := fun q => IsSumLePred66 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine norm_abs_eq_zero_of_has_sum_lem
        (a := fun n => ((PowerSeries.coeff n (IsCoreArithmeticEqZeroPred30 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => has_sum_coeff_eq_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [coeff_eq_lem_986] at h0
    · refine norm_abs_eq_zero_of_has_sum_lem
        (a := fun n => ((PowerSeries.coeff n (IsCoreArithmeticEqZeroPred30 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (IsCoreArithmeticEqZeroPred30 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [coeff_eq_lem_986, coeff_eq_lem_398, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (has_sum_coeff_eq_of_norm_lem (k := 3) (by norm_num) 240 3 hq).sub
          ((has_sum_coeff_eq_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end Corollaries
