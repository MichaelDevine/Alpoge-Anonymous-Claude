module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_eq_lem_19000 (hInt : IsIntegrableNormNeZeroPred) (h_le_hyp_4390 : IsAbelianHeightsEqPred1062) : IsAbelianHeightsNeZeroPred2 :=
  h_le_hyp_4390 hInt

theorem core_arithmetic_prop_lem_2062 (hInt : IsIntegrableAbsNeZeroPred) (h_le_hyp_4390 : IsAbelianHeightsEqPred590) :
    IsAbsNeZeroPred42 :=
  h_le_hyp_4390 hInt

theorem core_arithmetic_prop_lem_2072 (coeffSumPolyDef : IsSumLePred36) (h_step_hyp_47336 : IsAbelianHeightsEqPred300) :
    IsNormNeZeroPred2 :=
  h_step_hyp_47336 coeffSumPolyDef

theorem core_arithmetic_prop_lem_396 (coeffSumPolyDef : IsSumLePred36) (h_step_hyp_47336 : IsAbelianHeightsEqPred300)
    (h_step_hyp_32798 : IsAbelianHeightsEqPred398) : IsAbelianHeightsLePred80 :=
  h_step_hyp_32798 (h_step_hyp_47336 coeffSumPolyDef)

theorem core_arithmetic_prop_lem_2926 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (h_step_hyp_41752 : IsIntegrableAbsNeZeroPred) (h_step_hyp_5506 : IsAbelianHeightsEqPred590) (coeffSumPolyDef : IsSumLePred36)
    (h_step_hyp_47336 : IsAbelianHeightsEqPred300) (hDiv : CombinatoricsGraphNs954) (h_step_hyp_20206 : IsAbelianHeightsEqPred788)
    (h_eq_hyp_5370 : IsAbelianHeightsEqPred676) : IsAbelianHeightsEqPred18 :=
  fun habc ↦ h_eq_hyp_5370 (h_step_hyp_23006 h_step_hyp_61156) (h_step_hyp_5506 h_step_hyp_41752) (h_step_hyp_47336 coeffSumPolyDef) hDiv (h_step_hyp_20206 habc)

theorem core_arithmetic_prop_lem_1746 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (hComp : IsAbelianHeightsEqPred804) : AbelianHeightsStruct156 :=
  hComp (h_step_hyp_23006 h_step_hyp_61156)

theorem core_arithmetic_prop_lem_1656 (h_step_hyp_21286 : PrimeSpectrumStruct22) (h_eq_hyp_3940 : IsAbelianHeightsEqPred346)
    (h_step_hyp_5028 : PrimeSpectrumIdealNormIdealStruct12) (h_step_hyp_496 : AbelianHeightsStruct186) (h_step_hyp_22864 : PrimeSpectrumIdealNormIdealStruct)
    (h_step_hyp_31214 : IsAbelianHeightsEqPred778) : AbelianHeightsStruct40 :=
  h_step_hyp_31214 (h_eq_hyp_3940 h_step_hyp_21286) h_step_hyp_5028 h_step_hyp_496 h_step_hyp_22864

theorem core_arithmetic_prop_lem_2200 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (hComp : IsAbelianHeightsEqPred804) (h_step_hyp_21286 : PrimeSpectrumStruct22) (h_eq_hyp_3940 : IsAbelianHeightsEqPred346)
    (h_step_hyp_5028 : PrimeSpectrumIdealNormIdealStruct12) (h_step_hyp_496 : AbelianHeightsStruct186) (h_step_hyp_22864 : PrimeSpectrumIdealNormIdealStruct)
    (h_step_hyp_31214 : IsAbelianHeightsEqPred778) (h_eq_hyp_5370 : IsAbelianHeightsEqPred740) : IsAbelianHeightsEqPred86 :=
  (h_eq_hyp_5370 (core_arithmetic_prop_lem_1656 h_step_hyp_21286 h_eq_hyp_3940 h_step_hyp_5028 h_step_hyp_496 h_step_hyp_22864 h_step_hyp_31214)
    (core_arithmetic_prop_lem_1746 h_step_hyp_61156 h_step_hyp_23006 hComp)).1

theorem core_arithmetic_prop_lem_108 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (hComp : IsAbelianHeightsEqPred804) (h_step_hyp_21286 : PrimeSpectrumStruct22) (h_eq_hyp_3940 : IsAbelianHeightsEqPred346)
    (h_step_hyp_5028 : PrimeSpectrumIdealNormIdealStruct12) (h_step_hyp_496 : AbelianHeightsStruct186) (h_step_hyp_22864 : PrimeSpectrumIdealNormIdealStruct)
    (h_step_hyp_31214 : IsAbelianHeightsEqPred778) (h_eq_hyp_5370 : IsAbelianHeightsEqPred740) : IsAbelianHeightsEqPred224 :=
  (h_eq_hyp_5370 (core_arithmetic_prop_lem_1656 h_step_hyp_21286 h_eq_hyp_3940 h_step_hyp_5028 h_step_hyp_496 h_step_hyp_22864 h_step_hyp_31214)
    (core_arithmetic_prop_lem_1746 h_step_hyp_61156 h_step_hyp_23006 hComp)).2

theorem core_arithmetic_prop_lem_2394 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (hInt : IsAbelianHeightsEqPred164) (h_step_hyp_7690 : IsAbelianHeightsLePred30) (h_step_hyp_21286 : IsAbelianHeightsNeZeroPred84)
    (h_le_hyp_8720 : IsAbelianHeightsLePred20) (hTop : IsAbelianHeightsLePred42) : IsAbelianHeightsNeZeroPred80 :=
  hTop (h_step_hyp_23006 h_step_hyp_61156) fun ε K hε hε' hK h ↦
    h_le_hyp_8720 ε K hε hε' hK h_step_hyp_21286 (h_step_hyp_7690 ε K hε hε' hK (hInt ε K h))

theorem core_arithmetic_prop_lem_354 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (h_step_hyp_59292 : IsNormExistsPred58) (h_step_hyp_20206 : IsAbelianHeightsEqPred208) (h_step_hyp_3342 : IsCoprimeAbsExistsPred8)
    (h_eq_hyp_5358 : IsAbelianHeightsEqPred112) : IsAbelianHeightsEqPred364 :=
  fun h ↦ h_eq_hyp_5358 h_step_hyp_3342 (h_step_hyp_20206 (h_step_hyp_23006 h_step_hyp_61156) h_step_hyp_59292 h)

theorem core_arithmetic_iff_lem_696 (zmodDef_244 : IsAbelianHeightsEqPred18) (h_step_hyp_46760 : IsAbelianHeightsEqPred364) :
    IsAbelianHeightsExistsPred226 ↔ IsAbelianHeightsExistsPred222 :=
  ⟨fun h ↦ (zmodDef_244 h).1, h_step_hyp_46760⟩

theorem core_arithmetic_prop_lem_3860 (h_eq_hyp_2486 : IsAbelianHeightsExistsPred152) (h_step_hyp_32798 : IsAbelianHeightsEqPred652) :
    IsAbelianHeightsEqPred280 :=
  h_step_hyp_32798 h_eq_hyp_2486

theorem core_arithmetic_prop_lem_1020 (h_step_hyp_61156 : IsIntegrableNormNeZeroPred) (h_step_hyp_23006 : IsAbelianHeightsEqPred1062)
    (h_step_hyp_59292 : IsNormExistsPred58) (hComp : IsAbelianHeightsEqPred738) : IsAbelianHeightsExistsPred268 :=
  hComp (h_step_hyp_23006 h_step_hyp_61156) h_step_hyp_59292

end Corollaries
