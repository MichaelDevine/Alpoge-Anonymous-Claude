import Proofs.General.AuxLemmas1681
import Proofs.Matrix.MatrixDetSubmoduleLe13
import Proofs.Matrix.MatrixDetSubmodule38
import Proofs.Matrix.MatrixDetTraceEq36
import Proofs.General.AuxLemmas1639
import Proofs.Matrix.MatrixSubgroupComplexLe3
import Proofs.Integration.IntegralMatrixDetMem
import Proofs.Matrix.MatrixTraceSubmoduleLt2
import Proofs.Matrix.MatrixTraceSubmoduleEqZero3
import Proofs.Matrix.MatrixDetFinrank16
import Proofs.Matrix.MatrixDetTrace31
import Proofs.Matrix.MatrixTraceSubmoduleEq13
import Proofs.Matrix.MatrixSubmoduleLinearMap116
import Proofs.Matrix.MatrixSubmoduleLinearMapIff9

set_option autoImplicit false
namespace aux_sym_2281.aux_sym_214
open AuxNs4663

theorem aux_sym_1335 : complexDef_17 := IntegralMatrixNs.aux_sym_1335 (aux_lem_31696 ⟨⟩) (aux_lem_18730 ⟨⟩) (aux_lem_5448 ⟨⟩) (aux_lem_9904 ⟨⟩)
theorem aux_sym_4706 : auxDef_11677 := MatrixSubgroupNs4.aux_sym_4706 aux_sym_1335
theorem aux_sym_1678 : auxDef_8430 := MatrixDetNs47.aux_lem_27367 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_7713 ⟨⟩) (aux_lem_13765 ⟨⟩) aux_sym_4706
  (MatrixDetNs14.aux_sym_5903 AuxNs383.aux_sym_214.aux_lem_29 AuxNs383.aux_sym_214.aux_sym_47 aux_sym_4706) AuxNs4221.aux_sym_4494
theorem aux_sym_8060 : auxDef_2992 := MatrixTraceNs10.aux_lem_12873 (aux_lem_31696 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_27959 ⟨⟩) (aux_lem_9904 ⟨⟩) (aux_lem_1049 ⟨⟩)
theorem aux_sym_1139 : auxDef_3747 := MatrixTraceNs6.aux_sym_1139 (aux_lem_31696 ⟨⟩) (aux_lem_28979 ⟨⟩)

theorem aux_lem_14395 : auxDef_11364 :=
  AuxNs2912.aux_lem_12893 (aux_lem_31696 ⟨⟩) aux_sym_1335 aux_sym_1678 (B.aux_decl_33 (aux_lem_31696 ⟨⟩) (aux_lem_28979 ⟨⟩)) aux_sym_8060 aux_sym_1139 (AuxNs3645.aux_sym_7649 aux_sym_8060 aux_sym_1139) (MatrixDetNs56.aux_sym_344 (aux_lem_31696 ⟨⟩) aux_sym_8060)
    (U.aux_sym_1125 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_12551 ⟨⟩) (aux_lem_27053 ⟨⟩) (aux_lem_5695 ⟨⟩) aux_sym_8060)
    (MatrixSubmoduleNs.aux_sym_8860 (aux_lem_31696 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_5569 ⟨⟩) aux_sym_8060 aux_sym_1139)
    (MatrixSubmoduleNs13.aux_sym_2028 (aux_lem_31696 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28979 ⟨⟩) (aux_lem_9904 ⟨⟩) aux_sym_8060)

end aux_sym_2281.aux_sym_214
