import Proofs.General.AuxLemmas319
import Proofs.General.AuxExistsLemmas
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom6

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_10293 : intermediateFieldMvpolyComplexDef_7 :=
  aux_lem_1530 AuxNs5216.aux_lem_12228 aux_lem_4527 aux_sym_785

theorem hyperbolicFinite : HyperbolicFiniteInternal := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact aux_lem_10293 k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem aux_lem_20597 : intermediateFieldMvpolyComplexDef_2 :=
  aux_lem_12567 AuxNs5216.aux_lem_12228 aux_lem_4527 aux_sym_6796

theorem aux_lem_28965 : intermediateFieldMvpolyIdealDef_9 := aux_lem_26441 AuxNs5216.aux_lem_13834 aux_lem_4527

end aux_sym_5167.AuxNs5459
