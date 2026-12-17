import Proofs.NumberField.NumberFieldMatrixTraceExists
import Proofs.NumberField.NumberFieldMatrixSubmoduleDefs
import Proofs.NumberField.NumberFieldMatrixSubmoduleSubset
import Proofs.NumberField.NumberFieldMatrixSubmodule12
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe9
import Proofs.Matrix.MatrixComplexFinsetIff
import Proofs.Matrix.MatrixDetComplex82
import Proofs.Matrix.MatrixSubmoduleRingHomEq11
import Proofs.Matrix.MatrixDetTraceEq31
import Proofs.Matrix.MatrixDetSubmoduleEq53
import Proofs.Matrix.MatrixTraceFinrankEq5
import Proofs.Matrix.MatrixZmodFinset3
import Proofs.Matrix.MatrixTraceSubmoduleEq23
import Proofs.Matrix.MatrixRingHomComplex10
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe8
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem aux_lem_14906 (E : Ext) (h0 : auxDef_6) (h1 : AuxNs474) (aux_sym_10871 : aux_sym_6067) (tr : aux_sym_7288.aux_sym_10769) (aux_sym_4960 : aux_sym_2594.auxDef_5618) (nz : aux_sym_2594.matrixDef_173) : traceFinrankDef_2 :=
  aux_sym_6397.beta nz E h0 h1 aux_sym_10871 (aux_sym_3763 E.fr.aux_sym_9303) (aux_sym_7288.K.aux_lem_30650 E tr aux_sym_4960) (aux_sym_7288.K.aux_lem_13366 E) (aux_sym_7288.K.aux_lem_10217 E)
theorem aux_lem_8274 (E : Ext) (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463) (g2 : auxDef_7251) (h0 : auxDef_6) (h1 : AuxNs474) (aux_sym_10871 : aux_sym_6067) (tr : aux_sym_7288.aux_sym_10769) (aux_sym_4960 : aux_sym_2594.auxDef_5618)
    (b : traceFinrankDef_2) : numberFieldFinrankRingHomDef_39 :=
  have aux_sym_4711 := aux_lem_839 E aux_sym_629 aux_lem_28491 aux_lem_6572
  aux_lem_24232 E g2 h0 (aux_lem_31183 E aux_sym_629 (aux_lem_4452 E)) (aux_lem_22065 E (aux_lem_18273 E) (aux_sym_3763 E.fr.aux_sym_9303) (aux_lem_18388 E) (aux_sym_6397.aux_lem_6863 E)) aux_sym_4711
    (aux_lem_33116 aux_sym_5558 aux_sym_629 E aux_lem_20784 aux_lem_6572 aux_sym_4711 (aux_sym_7288.G.aux_lem_14729 ⟨E.fr.aux_sym_9303, E.fr.hL2, E.aux_sym_2765.1, E.aux_sym_2765.2.1, E.aux_sym_2765.2.2.1, E.aux_sym_2765.2.2.2.1,
      E.aux_sym_2765.2.2.2.2.1, E.aux_sym_2765.2.2.2.2.2.1, aux_sym_5558, aux_sym_629⟩ E.fr.aux_sym_2854))
    (aux_sym_6397.aux_decl_70 E h0 h1 aux_sym_10871 (aux_sym_7288.K.aux_lem_30650 E tr aux_sym_4960) (aux_sym_7288.K.aux_lem_13366 E) (aux_sym_7288.K.aux_lem_10217 E)) (AuxNs4500.aux_lem_21752 E h0 h1 (aux_lem_18273 E) aux_sym_4711 b)
    (aux_lem_12760 E aux_sym_5558 aux_sym_629 aux_lem_6572 aux_sym_4711)
end aux_sym_2832.aux_sym_6662
