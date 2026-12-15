module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_prop_lem_1424 (h_step_hyp_23014 : PolyNatDegStruct6) (hSub : PolyCoprimeNatDegStruct2)
    (h_step_hyp_20206 : IsPolyPrimeZmodExistsPred) (h_step_hyp_34406 : IsPrimeCardZmodEqZeroPred) (h_step_hyp_55074 : IsAbelianHeightsEqPred294) : IsPrimeZmodLePred10 :=
  h_step_hyp_55074 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406

theorem core_arithmetic_prop_lem_1862 (h_step_hyp_23014 : PolyNatDegStruct6) (hSub : PolyCoprimeNatDegStruct2)
    (h_step_hyp_20206 : IsPolyPrimeZmodExistsPred) (h_step_hyp_34406 : IsPrimeCardZmodEqZeroPred) (h_step_hyp_55074 : IsAbelianHeightsEqPred294) (h_step_hyp_61488 : IsPrimeZmodEqZeroPred2)
    (h_step_hyp_25126 : IsAbelianHeightsEqPred538) : IsPrimeLePred22 :=
  h_step_hyp_25126 (core_arithmetic_prop_lem_1424 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406 h_step_hyp_55074) h_step_hyp_61488

theorem core_arithmetic_prop_lem_2642 (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_30316 : IsAbelianHeightsEqPred1094) :
    LinearRecurrenceNs114 :=
  h_step_hyp_30316 h_step_hyp_25126

theorem core_arithmetic_eq_lem_7490 (h_step_hyp_4038 : AbelianHeightsStruct24) (h_eq_hyp_3882 : IsAbelianHeightsEqPred136) : IsPrimeCoeffDvdPred :=
  h_eq_hyp_3882 h_step_hyp_4038

theorem core_arithmetic_prop_lem_542 (h_step_hyp_4038 : AbelianHeightsStruct24) (h_step_hyp_56910 : AbelianHeightsStruct56)
    (hAdd : AbelianHeightsStruct136) (h_step_hyp_11990 : InjStruct56) (h_step_hyp_6654 : InjStruct54)
    (h_step_hyp_23014 : PolyNatDegStruct6) (hSub : PolyCoprimeNatDegStruct2) (h_step_hyp_20206 : IsPolyPrimeZmodExistsPred)
    (h_step_hyp_34406 : IsPrimeCardZmodEqZeroPred) (h_step_hyp_55074 : IsAbelianHeightsEqPred294) (h_step_hyp_61488 : IsPrimeZmodEqZeroPred2) (h_eq_hyp_3882 : IsAbelianHeightsEqPred136)
    (hType : IsAbelianHeightsEqPred744) : IsAbelianHeightsEqPred870 :=
  hType h_step_hyp_56910 hAdd h_step_hyp_11990 h_step_hyp_6654 (core_arithmetic_prop_lem_1424 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406 h_step_hyp_55074) h_step_hyp_61488
    (core_arithmetic_eq_lem_7490 h_step_hyp_4038 h_eq_hyp_3882)

theorem core_arithmetic_prop_lem_2656 (h_step_hyp_4038 : AbelianHeightsStruct24) (h_step_hyp_56910 : AbelianHeightsStruct56)
    (hAdd : AbelianHeightsStruct136) (h_eq_hyp_688 : CoeffStruct14) (h_step_hyp_11990 : InjStruct56)
    (h_step_hyp_6654 : InjStruct54) (h_step_hyp_23014 : PolyNatDegStruct6) (hSub : PolyCoprimeNatDegStruct2)
    (h_step_hyp_20206 : IsPolyPrimeZmodExistsPred) (h_step_hyp_34406 : IsPrimeCardZmodEqZeroPred) (h_step_hyp_55074 : IsAbelianHeightsEqPred294) (h_step_hyp_61488 : IsPrimeZmodEqZeroPred2)
    (h_eq_hyp_3882 : IsAbelianHeightsEqPred136) (hType : IsAbelianHeightsEqPred744) (h_step_hyp_44392 : IsAbelianHeightsEqPred836) : IsAbelianHeightsExistsPred82 :=
  h_step_hyp_44392 h_step_hyp_4038 h_eq_hyp_688
    (core_arithmetic_prop_lem_542 h_step_hyp_4038 h_step_hyp_56910 hAdd h_step_hyp_11990 h_step_hyp_6654 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406 h_step_hyp_55074 h_step_hyp_61488 h_eq_hyp_3882
      hType)

theorem core_arithmetic_prop_lem_456 (h_step_hyp_4038 : AbelianHeightsStruct24) (h_step_hyp_56910 : AbelianHeightsStruct56)
    (hAdd : AbelianHeightsStruct136) (h_eq_hyp_688 : CoeffStruct14) (h_step_hyp_11990 : InjStruct56)
    (h_step_hyp_6654 : InjStruct54) (h_step_hyp_23014 : PolyNatDegStruct6) (hSub : PolyCoprimeNatDegStruct2)
    (h_step_hyp_20206 : IsPolyPrimeZmodExistsPred) (h_step_hyp_34406 : IsPrimeCardZmodEqZeroPred) (h_step_hyp_55074 : IsAbelianHeightsEqPred294) (h_step_hyp_61488 : IsPrimeZmodEqZeroPred2)
    (h_step_hyp_25126 : IsAbelianHeightsEqPred538) (h_eq_hyp_3882 : IsAbelianHeightsEqPred136) (hType : IsAbelianHeightsEqPred744) (h_step_hyp_44392 : IsAbelianHeightsEqPred836)
    (h_mem_hyp_4378 : IsAbelianHeightsEqPred1074) (h_step_hyp_44320 : IsHasSumCoeffEventuallyPred) (h_step_hyp_30316 : IsAbelianHeightsEqPred1094)
    (h_eq_hyp_9460 : IsAbelianHeightsEqPred1154) : IsHasSumEventuallyPred2 :=
  h_eq_hyp_9460
    (core_arithmetic_prop_lem_2656 h_step_hyp_4038 h_step_hyp_56910 hAdd h_eq_hyp_688 h_step_hyp_11990 h_step_hyp_6654 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406 h_step_hyp_55074 h_step_hyp_61488 h_eq_hyp_3882
      hType h_step_hyp_44392)
    h_mem_hyp_4378 h_step_hyp_44320 h_eq_hyp_688 h_step_hyp_4038
    (core_arithmetic_prop_lem_2642 (core_arithmetic_prop_lem_1862 h_step_hyp_23014 hSub h_step_hyp_20206 h_step_hyp_34406 h_step_hyp_55074 h_step_hyp_61488 h_step_hyp_25126) h_step_hyp_30316)

end Corollaries
