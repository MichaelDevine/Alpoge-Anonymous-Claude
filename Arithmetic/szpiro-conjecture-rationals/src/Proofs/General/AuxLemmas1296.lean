module
public import Proofs.General.AuxLeLemmas131
public import Proofs.General.AuxLemmas1289
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep3
public import Proofs.Weierstrass.WeierstrassComplexDerivLe3
public import Proofs.Measure.MeasurableMeasureSubgroupEq
public import Proofs.Calculus.ComplexDerivNormLe2
public import Proofs.Computability.Computable126
public import Proofs.Weierstrass.WeierstrassComplexDeriv6
public import Proofs.Weierstrass.WeierstrassComplexDerivLe4
public import Proofs.Measure.MeasureIntegrableIntegralMem3
public import Proofs.Weierstrass.WeierstrassComplexNormLe2
public import Proofs.Computability.Computable125
public import Proofs.Weierstrass.MeasureWeierstrassComplexLt
public import Proofs.Prime.PrimeLogFinsetLe12
public import Proofs.Weierstrass.WeierstrassMatrixDetEqZero2
public import Proofs.Matrix.MatrixDetSubmoduleEqZero2
public import Proofs.Weierstrass.WeierstrassFinsetProdEq3
public import Proofs.Measure.MeasureComplexDistLe4
public import Proofs.PowerSeries.PowerSeriesComplexCoeff3
public import Proofs.General.ExpLe5
public import Proofs.General.Log19
public import Proofs.Weierstrass.WeierstrassPrimeComplex4
public import Proofs.Weierstrass.WeierstrassComplexDerivIff
public import Proofs.Analytic.ComplexAnalyticFilter3
public import Proofs.General.LogLe34
public import Proofs.General.CardIUnion
public import Proofs.Weierstrass.IntegralWeierstrassComplexLe
public import Proofs.Measure.MeasureComplexEnnrealLe
public import Proofs.Weierstrass.WeierstrassTendstoNhdsEq
public import Proofs.Measure.MeasureIntegrableIntegralEq36
public import Proofs.Weierstrass.WeierstrassMatrixDetEq3
public import Proofs.Weierstrass.WeierstrassLinIndepPrimeLe2
public import Proofs.Computability.Computable129
public import Proofs.Weierstrass.WeierstrassMatrixCoprime
public import Proofs.Weierstrass.WeierstrassPrimeFinsetEq
public import Proofs.Prime.PrimeLogFinsetLe13
public import Proofs.Complex.ComplexLogCard
public import Proofs.Measure.MeasureSubgroupComplexLe
public import Proofs.NumberField.NumberFieldComputableCard3
public import Proofs.General.AuxLemmas1290
public import Proofs.General.AuxLemmas1293

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_10448 : auxDef_13404 auxDef_11450 :=
  aux_lem_22771 aux_lem_33145 aux_lem_19174
    aux_lem_3941 aux_lem_12165
    (aux_lem_30948 aux_lem_12165 aux_lem_30157)
    (aux_lem_22499 aux_lem_6047 (aux_lem_21815 aux_lem_30157))

theorem aux_lem_17113 : weierstrassComplexLogDef_7 auxDef_9683 :=
  aux_lem_24727 aux_lem_30435 aux_lem_22263 aux_lem_8793
    aux_lem_4266 aux_lem_15814 aux_lem_2657 aux_lem_33516
    aux_lem_4421 aux_lem_16813 aux_lem_25274 aux_lem_31356
    aux_lem_4210 aux_lem_6739 aux_lem_5164 aux_lem_27598 aux_lem_3246

theorem aux_lem_23203 : weierstrassComplexDef_24 auxDef_5445 :=
  aux_lem_20404 aux_lem_12511 aux_lem_17113 aux_lem_10448
    aux_lem_31646 aux_lem_21956 aux_lem_12677 aux_lem_30625

theorem aux_lem_23731 (h_step_40194 : auxDef_3017) : auxDef_930 :=
  aux_lem_3914 aux_lem_10396 aux_lem_17113
    aux_lem_10448 h_step_40194 aux_lem_31646 aux_lem_21956 aux_lem_27259
    aux_lem_12677 aux_lem_30625

theorem aux_lem_21849 : complexDerivNormDef_10 auxDef_12780 :=
  aux_lem_15556 aux_lem_6797 aux_lem_12477 aux_lem_14230
    aux_lem_21148 aux_lem_27124 aux_lem_26759
    aux_lem_33145 aux_lem_10448 aux_lem_9350 aux_lem_12165
    (aux_lem_30948 aux_lem_12165 aux_lem_30157) aux_lem_30157

theorem aux_lem_22014 : weierstrassComplexDerivDef auxDef_12006 :=
  aux_lem_13637 aux_lem_16469 aux_lem_21849 aux_lem_31646
    aux_lem_21956 aux_lem_28699 aux_lem_31418

theorem aux_lem_2260 (h_step_8240 : auxDef_8006) (h_step_35765 : auxDef_5999)
    (h_step_48679 : auxDef_639) : auxDef_11470 :=
  aux_lem_20398 aux_lem_24156 aux_lem_33171 aux_lem_32761
    aux_lem_14152 aux_lem_16660 aux_lem_20552
    aux_lem_21849 aux_lem_17113 h_step_8240 h_step_35765 h_step_48679 aux_lem_25427
    aux_lem_9874 aux_sym_1092 aux_lem_32533.1 aux_lem_32533.2.2.1
    aux_lem_26696
    aux_lem_31646 aux_lem_21956 aux_lem_12486 aux_lem_27259
    aux_lem_19381 aux_lem_28699

theorem aux_lem_16972 (h_step_8240 : auxDef_8006) (h_step_35765 : auxDef_5999)
    (h_step_48679 : auxDef_639) : auxDef_3983 :=
  aux_lem_11175 aux_lem_24156 aux_lem_33171
    aux_lem_25447 aux_lem_21628 aux_lem_20552
    aux_lem_21849 aux_lem_17113 h_step_8240 h_step_35765 h_step_48679 aux_lem_25427
    aux_lem_9874 aux_sym_1092 aux_lem_32533.1 aux_lem_32533.2.2.1
    aux_lem_26696 aux_lem_31646 aux_lem_21956 aux_lem_12486
    aux_lem_27259 aux_lem_19381

theorem aux_lem_17659 (h_step_40194 : auxDef_3017) (h_step_8240 : auxDef_8006)
    (h_step_35765 : auxDef_5999) (h_step_48679 : auxDef_639) : auxDef_10405 :=
  aux_lem_22303 aux_lem_15242 (aux_lem_23731 h_step_40194)
    (aux_lem_2260 h_step_8240 h_step_35765 h_step_48679) aux_lem_12242 aux_lem_31646
    aux_lem_6913 aux_lem_27259
    (aux_lem_27675 aux_lem_12486 aux_lem_23794
      (aux_lem_10697 aux_lem_30260) aux_lem_10490)

theorem aux_lem_8013 :
    computableDef_104 ∧ computableDef_75 ∧ computableDef_133 :=
  ⟨aux_lem_2586, aux_lem_23115, aux_lem_33409⟩

theorem aux_lem_9139 (h_step_46287 : weierstrassComplexLogDef_8) : complexLogDef_9 :=
  aux_lem_4420 h_step_46287 aux_lem_6913
    (aux_lem_27675 aux_lem_12486 aux_lem_23794
      (aux_lem_10697 aux_lem_30260) aux_lem_10490)
    aux_lem_9350 aux_lem_31646

theorem aux_lem_11254 (h_step_39660 : weierstrassNumberFieldFinrankDef_44) : auxDef_5596 := aux_lem_20771 h_step_39660

theorem aux_lem_11408 (h_step_41315 : complexDerivNormDef_2) (h_step_43202 : complexNormExpDef_12) (aux_sym_7648 : complexDerivNormDef_7)
    (h_step_15592 : weierstrassComplexDef_35) : complexLogDef_10 :=
  aux_lem_30419 h_step_41315 h_step_43202 aux_sym_7648 h_step_15592 aux_lem_28699 aux_lem_31418
    aux_lem_6913
    (aux_lem_27675 aux_lem_12486 aux_lem_23794
      (aux_lem_10697 aux_lem_30260) aux_lem_10490)
    aux_lem_9350 aux_lem_31646 aux_lem_21956

theorem aux_lem_7286 : finsetCardDef_63 := aux_lem_25368 aux_lem_32533.1

theorem aux_lem_19501 : auxDef_14211 :=
  aux_lem_23514 aux_lem_25427 aux_lem_9874 aux_sym_1092
    aux_sym_10130

theorem aux_lem_31906 (h_step_35765 : auxDef_5999) (h_step_48679 : auxDef_639) :
    auxDef_10194 :=
  aux_lem_20250 aux_lem_7286 h_step_35765 h_step_48679 aux_lem_25427
    aux_lem_9874

theorem aux_lem_25580 (h_step_48398 : weierstrassSubmoduleLinIndepDef_6) (h_step_35765 : auxDef_5999) (h_step_48679 : auxDef_639) :
    weierstrassSubmoduleLinIndepDef_4 :=
  aux_lem_4958 h_step_48398 h_step_35765 h_step_48679 aux_lem_25427 aux_lem_9874

end AuxNs3019
