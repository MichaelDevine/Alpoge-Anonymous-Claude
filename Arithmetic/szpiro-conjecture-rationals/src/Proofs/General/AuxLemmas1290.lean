module
public import Proofs.General.AuxLemmas1286
public import Proofs.Calculus.ComplexDerivEq
public import Proofs.Measure.MeasurableMeasureSubgroupEq2
public import Proofs.Measure.MeasureComplexDistLe5
public import Proofs.Measure.MeasureIntegrableIntegralEq35
public import Proofs.Calculus.ComplexDerivNhdsLt3
public import Proofs.Measure.MeasureIntegrableIntegralMem4
public import Proofs.Calculus.ComplexDerivNormLe3
public import Proofs.Weierstrass.MeasureIntegrableIntegral3
public import Proofs.Topology.PrimeEventuallyFilterLe
public import Proofs.Weierstrass.WeierstrassPrimeComplex3
public import Proofs.Matrix.MatrixDetSubmodule30
public import Proofs.Weierstrass.WeierstrassMatrixCoprime2
public import Proofs.Weierstrass.WeierstrassMatrixDetEq
public import Proofs.Weierstrass.WeierstrassComplexDerivLe2
public import Proofs.Weierstrass.WeierstrassMatrixDetEqZero
public import Proofs.Weierstrass.WeierstrassComplexDeriv5
public import Proofs.Weierstrass.MeasureWeierstrassComplexLt2
public import Proofs.Matrix.MatrixDetSubmoduleEqZero3
public import Proofs.Weierstrass.WeierstrassMatrixTendstoLe
public import Proofs.Weierstrass.MeasureIntegrableIntegral2
public import Proofs.Weierstrass.WeierstrassLinIndepPrimeLe
public import Proofs.General.AuxLemmas1285
public import Proofs.General.AuxLemmas488
public import Proofs.General.AuxLemmas1292

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_11060 : complexNormExpDef_8 :=
  aux_lem_6538 aux_lem_9350 aux_lem_12165
    (aux_lem_30948 aux_lem_12165 aux_lem_30157) aux_lem_30157 aux_lem_26854
    aux_lem_6394 aux_lem_26950 aux_lem_32457

theorem aux_lem_9563 : complexDerivNormDef_3 :=
  aux_lem_12275 aux_lem_9350 aux_lem_12165
    (aux_lem_30948 aux_lem_12165 aux_lem_30157) aux_lem_30157 aux_lem_26854
    aux_lem_6394 aux_lem_26950 aux_lem_32457 aux_lem_22268
    aux_lem_30333 aux_lem_9079 aux_lem_18322

theorem aux_lem_13234 : weierstrassComplexLogDef_3 :=
  aux_lem_2472 aux_sym_1092 aux_lem_32533.1 aux_lem_7673

theorem aux_lem_28699 : weierstrassDef_37 :=
  aux_lem_7762 aux_lem_26338

theorem aux_lem_31418 : weierstrassComplexNormDef_2 :=
  aux_lem_9662 aux_lem_28191

theorem aux_lem_19332 : auxDef_10935 :=
  aux_lem_28466 aux_lem_31646 aux_lem_21956 aux_lem_12486
    aux_lem_27259 aux_lem_8531 aux_lem_9350 aux_lem_27598
    aux_lem_13958 aux_lem_4234 aux_lem_12165
    (aux_lem_30948 aux_lem_12165 aux_lem_30157) aux_lem_30157 aux_lem_26854
    aux_lem_6394 aux_lem_26950 aux_lem_32457 aux_lem_22268
    aux_lem_30333 aux_lem_9079 aux_lem_18322 aux_lem_7948
    aux_sym_1092 aux_lem_32533.1 aux_lem_7673 aux_lem_32533.2.2.1
    aux_lem_26696 aux_lem_7072 aux_lem_16034 aux_lem_28699
    aux_lem_1476 (fun habc ↦ (aux_sym_10844 habc).2.1)
    (fun habc ↦ aux_sym_6614 (aux_sym_1957 habc))
    (fun habc ↦ aux_sym_10386 (aux_sym_1957 habc))

theorem aux_lem_3372 : weierstrassComplexDerivDef_2 :=
  aux_lem_29420 aux_lem_31646 aux_lem_21956 aux_lem_9563
    aux_lem_28699 aux_lem_31418

theorem aux_lem_2874 : weierstrassComplexDef_17 :=
  aux_lem_31233 aux_lem_31646 aux_lem_21956 aux_lem_8531
    aux_lem_12677 aux_lem_26854 aux_lem_30625

theorem aux_lem_20791 (habc : aux_decl_844) : weierstrassSubmoduleLinIndepDef_3 :=
  aux_lem_31829 aux_lem_13234 aux_lem_32533.2.2.1
    (aux_sym_6614 (aux_sym_1957 habc)) aux_lem_26696

theorem aux_lem_17482 : weierstrassComplexDef_16 :=
  aux_lem_28939 aux_sym_6140 aux_lem_28191

theorem aux_lem_19381 : weierstrassPrimeComplexDef_2 :=
  aux_lem_25331 aux_lem_9350 aux_lem_27598 aux_lem_13958

theorem aux_lem_29028 : auxDef_13600 := fun habc ↦
  ⟨aux_lem_12950 aux_lem_31646 aux_lem_21956 aux_lem_12486
      aux_lem_27259 aux_lem_8531 aux_lem_19381 aux_lem_4234
      aux_lem_9563 (aux_sym_10844 habc).2.1 aux_lem_13234
      (aux_sym_10386 (aux_sym_1957 habc))
      (aux_lem_10162 aux_sym_1092 aux_lem_32533.1 aux_lem_7673
        aux_lem_32533.2.2.1 (aux_sym_6614 (aux_sym_1957 habc))
        aux_lem_26696 aux_lem_7072),
    aux_lem_20791 habc⟩

end AuxNs3019
