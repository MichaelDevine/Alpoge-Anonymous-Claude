import Proofs.General.AuxLemmas1111
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe16
import Proofs.General.AuxLemmas1151
import Proofs.NumberField.NumberFieldFinrankLogLe18
import Proofs.Computability.Computable97
import Proofs.Computability.ComputableFinsetSumMem4
import Proofs.Computability.ComputableFinsetSumMem5

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open aux_sym_5167.AuxNs1607

theorem aux_lem_25123 : numberFieldFinrankDef_69 :=
  aux_lem_27884 aux_lem_11463 aux_lem_1781 aux_lem_21181 aux_lem_21126 aux_lem_28075 aux_lem_488

theorem aux_lem_13172 : numberFieldDef_97 := aux_lem_837 aux_lem_11463 aux_lem_1781

theorem aux_lem_30325 : intermediateFieldNumberFieldFinrankDef_19 auxDef_7437 :=
  aux_lem_19262 aux_lem_30614 aux_lem_21149 aux_lem_25590 aux_lem_5150

theorem computable_lem_561 : Primrec auxDef_7437 := aux_lem_3522

theorem computable_lem_880 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) : Primrec₂ (auxDef_13755 B) :=
  aux_lem_14830 B hB

theorem computable_lem_801 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) : Computable₂ (auxDef_13755 B) :=
  aux_lem_30376 B hB

end aux_sym_5167.AuxNs1607.AuxNs3439
