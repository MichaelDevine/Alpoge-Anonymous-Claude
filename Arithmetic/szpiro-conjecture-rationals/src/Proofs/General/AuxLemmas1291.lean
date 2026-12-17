module
public import Proofs.General.LogEq3
public import Proofs.General.LogEq4
public import Proofs.Measure.MeasureSubgroupComplexLe3
public import Proofs.Weierstrass.MeasureWeierstrassComplexLt3
public import Proofs.Weierstrass.WeierstrassComplex5
public import Proofs.Weierstrass.WeierstrassComplexLogLe
public import Proofs.Convex.ConvexMeasureIntegrableEq
public import Proofs.Measure.MeasureIntegrableIntegralEq34
public import Proofs.Norm.ComplexNormExpLe4
public import Proofs.Weierstrass.WeierstrassMatrixDetLe
public import Proofs.Weierstrass.WeierstrassPrimeComplexLe

@[expose] public section

namespace AuxNs3019

theorem aux_lem_1344 : weierstrassComplexLogDef := aux_lem_2272 aux_lem_25743 aux_lem_31911

theorem aux_lem_21402 : complexNormExpDef_12 := aux_lem_18717 aux_lem_31911

theorem aux_lem_29688 : weierstrassLogDef_4 := aux_lem_24053 aux_lem_1344 aux_lem_22809

theorem aux_lem_7642 : weierstrassSubmoduleLinIndepDef_6 := aux_lem_25315 aux_lem_9321 aux_lem_21402 aux_lem_26331

theorem aux_lem_4008 : weierstrassComplexLogDef_8 :=
  aux_lem_5616 aux_lem_9321 aux_lem_21402 aux_lem_26331

theorem aux_lem_18345 :
    complexLogDef_4 ∧ weierstrassComplexLogDef_4 ∧ logDef_14 ∧ weierstrassComplexLogDef ∧ weierstrassComplexDef_35 ∧ weierstrassLogDef_4 ∧ complexDerivNormDef_2 ∧
      complexNormExpDef_12 ∧ complexDerivNormDef_7 ∧ weierstrassSubmoduleLinIndepDef_6 ∧ weierstrassComplexLogDef_8 :=
  ⟨aux_lem_821, aux_lem_25743, aux_lem_31911, aux_lem_1344, aux_lem_22809,
    aux_lem_29688, aux_lem_9321, aux_lem_21402, aux_lem_26331, aux_lem_7642,
    aux_lem_4008⟩

end AuxNs3019
