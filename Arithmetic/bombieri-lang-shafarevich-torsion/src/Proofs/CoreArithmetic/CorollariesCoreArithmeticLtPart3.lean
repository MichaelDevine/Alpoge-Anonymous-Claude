module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_lt_lem_902 {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma core_arithmetic_le_lem_460 (hInt : IsAbelianHeightsEqPred164) (habc : IsAbelianHeightsExistsPred226) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ IsAbsNeZeroPred22 ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (core_arithmetic_lt_lem_902 hK (le_max_left _ _))⟩

theorem core_arithmetic_prop_lem_568 (hInt : IsAbelianHeightsEqPred164) (h_le_hyp_8720 : IsAbelianHeightsLePred100)
    (h_step_hyp_3872 : IsAbelianHeightsExistsPred144) : IsAbelianHeightsEqPred422 := by
  intro habc
  refine h_step_hyp_3872 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := core_arithmetic_le_lem_460 hInt habc hε
  exact ⟨K, h_le_hyp_8720 ε K hε hε' hK h⟩

theorem core_arithmetic_prop_lem_3964 (hInt : IsAbelianHeightsEqPred164) (h_le_hyp_8720 : IsAbelianHeightsLePred30)
    (h_step_hyp_3872 : IsAbelianHeightsExistsPred196) : IsAbelianHeightsEqPred1008 := by
  intro habc
  refine h_step_hyp_3872 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := core_arithmetic_le_lem_460 hInt habc hε
  exact ⟨K, h_le_hyp_8720 ε K hε hε' hK h⟩

theorem core_arithmetic_prop_lem_1370 (hInt : IsAbelianHeightsEqPred164) (h_step_hyp_7690 : IsAbelianHeightsLePred30)
    (h_step_hyp_21286 : IsAbelianHeightsNeZeroPred84) (h_le_hyp_8720 : IsAbelianHeightsLePred20) (h_step_hyp_3872 : IsAbelianHeightsExistsPred186) : IsAbelianHeightsEqPred788 := by
  intro habc
  refine h_step_hyp_3872 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := core_arithmetic_le_lem_460 hInt habc hε
  exact ⟨K, h_le_hyp_8720 ε K hε hε' hK h_step_hyp_21286 (h_step_hyp_7690 ε K hε hε' hK h)⟩

theorem core_arithmetic_prop_lem_3586 (h_step_hyp_20206 : IsAbelianHeightsEqPred788) (h_step_hyp_45532 : IsAbelianHeightsEqPred432) :
    IsAbelianHeightsEqPred522 :=
  fun habc => h_step_hyp_45532 (h_step_hyp_20206 habc)

theorem core_arithmetic_prop_lem_3548 (h_step_hyp_20206 : IsAbelianHeightsEqPred788) (cardDef_78 : IsPrimeSpectrumEqPred2) :
    IsAbelianHeightsExistsPred226 → IsPrimeSpectrumAbsExistsPred4 :=
  fun habc => cardDef_78 (h_step_hyp_20206 habc)

end Corollaries
