module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq20
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq19

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem aux_lem_16784 (hKr : mvpolyMatrixZmodDef) (h_step_50127 : valuationMvpolyPolyDef_2)
    (h_step_14086 : matrixDetZmodDef_7) (h_step_23698 : matrixDetTraceDef_11)
    (h_step_17488 : polyZmodPrimeDef_2) (h_step_19722 : mvpolyPolyRingHomDef) (aux_sym_2643 : mvpolyIdealAlgHomDef_6)
    (h_step_30255 : polyIdealAlgHomDef) (h_step_7988 : zmodComplexDef_18) (h_step_8352 : matrixZmodFinsetDef)
    (h_step_14129 : complexDef_569) (h_step_12883 : complexDef_539) (h_step_3617 : auxDef_3268) (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3)
    (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293) (h_step_26073 : aux_sym_3910) (h_step_50015 : numberFieldFinrankIdealDef_25)
    (h_step_15831 : numberFieldFinrankIdealDef_8) (hD : matrixTraceSubgroupDef) (h_step_39657 : weierstrassNumberFieldZmodDef) : auxDef_11502 := by
  intro hL
  have hT : AuxStruct167 := ⟨hKr, h_step_50127, h_step_14086, h_step_23698, h_step_17488, h_step_19722, aux_sym_2643, h_step_30255, h_step_7988, h_step_8352, h_step_14129, h_step_12883,
    h_step_3617, h_step_8035, h_step_25124, h_step_30533, aux_sym_7253⟩
  exact ⟨aux_lem_10544 hT h_step_26073 h_step_50015 h_step_15831 hD h_step_39657 hL,
    aux_lem_13692 hT h_step_26073 h_step_50015 h_step_15831 hL⟩

end AuxNs3019
