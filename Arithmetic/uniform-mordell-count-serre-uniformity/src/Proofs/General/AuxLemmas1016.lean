import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldEq4
import Proofs.General.AuxLemmas1066
import Proofs.Matrix.MatrixDetTraceEq25
import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe7
import Proofs.Weierstrass.WeierstrassPolyLe
import Proofs.Weierstrass.WeierstrassComplexTendstoLe
import Proofs.Weierstrass.WeierstrassComplexNorm
import Proofs.Weierstrass.WeierstrassMatrixLinIndep
import Proofs.Weierstrass.WeierstrassMatrixFinrank
import Proofs.Matrix.MatrixTraceFinrank12
import Proofs.General.AuxLemmas1081
import Proofs.Weierstrass.WeierstrassMvpolyAlgHom
import Proofs.General.AuxLemmas1018
import Proofs.Weierstrass.WeierstrassIntermediateFieldMatrixMem
import Proofs.Calculus.ComplexDerivEventually13
import Proofs.Norm.ComplexNormFinset4
import Proofs.Weierstrass.WeierstrassZmodComplexLe
import Proofs.Norm.ComplexNormFinsetLt
import Proofs.General.ExpLogLe8
import Proofs.General.AuxLemmas1077
import Proofs.General.AuxLemmas1057
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace90
import Proofs.NumberField.NumberFieldMvpolyMatrix93
import Proofs.NumberField.NumberFieldPlaceFinrankLe64
import Proofs.Weierstrass.WeierstrassMod6
import Proofs.Weierstrass.WeierstrassMatrixComplexEq
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEq3
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEqZero
import Proofs.Weierstrass.WeierstrassComplexEq4
import Proofs.Weierstrass.WeierstrassNumberFieldComplex
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe4

namespace AuxNs3019.AuxNs6114

open aux_sym_4157

theorem aux_lem_18001 (hU : weierstrassComplexDef_31) (h_step_26352 : weierstrassComplexDef_6) (h_step_39657 : weierstrassNumberFieldZmodDef)
    (hSP : weierstrassComplexNormDef_2) (aux_sym_812 : matrixSubgroupZmodDef_6) (hD : matrixDetTraceDef_8) :
    auxDef_7105 := by
  have h_step_8232 : AuxNs6443 := aux_lem_27186
  have h_step_36870 : weierstrassNormExpDef := aux_lem_3927
  have h_step_35052 : weierstrassComplexNormDef_6 := aux_lem_13808 hU h_step_26352 hSP h_step_8232 h_step_36870
  have hDL : weierstrassIntermediateFieldNumberFieldDef_3 :=
    AuxNs6575.aux_lem_11952 AuxNs6575.aux_lem_5607
      AuxNs6575.aux_lem_2355
      AuxNs6575.aux_lem_12872
      AuxNs6575.aux_lem_13964
      AuxNs6575.aux_lem_22078
      AuxNs6575.aux_lem_19895
      AuxNs6575.aux_lem_2608
      AuxNs6575.aux_lem_30771
      AuxNs6575.aux_lem_21087
      AuxNs6575.aux_lem_31899
      h_step_26352 hSP h_step_36870 aux_lem_30559 h_step_35052
  have hAF : matrixZmodPrimeDef_25 :=
    aux_lem_2705 aux_lem_18564 aux_lem_25078 (aux_lem_12666 h_step_8232) aux_lem_10036
  have hLE : intermediateFieldNumberFieldMatrixDef_8 :=
    aux_lem_21021 h_step_8232 hSP hDL (aux_lem_2982 h_step_36870 hDL)
      (aux_lem_15209 aux_lem_32620 h_step_8232) (aux_lem_28555 aux_lem_20875 hDL) hAF aux_lem_16840
  exact aux_lem_26542 (aux_lem_27117 hU h_step_26352 h_step_39657 (aux_lem_29784 aux_sym_812 hD)) hLE
    aux_lem_19623

end AuxNs3019.AuxNs6114
