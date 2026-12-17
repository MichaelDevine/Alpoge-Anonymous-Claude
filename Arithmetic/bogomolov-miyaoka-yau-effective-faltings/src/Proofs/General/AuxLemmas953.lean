import Proofs.General.AuxLemmas860
import Proofs.NumberField.NumberFieldMvpolyFinrank73
import Proofs.NumberField.NumberFieldMvpolyFinrank86
import Proofs.Ideal.IdealLocalizationRingHomExists
import Proofs.Derivation.DerivationMvpolyRingHomMem
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal22
import Proofs.Valuation.ValuationMvpolySubmodule2
import Proofs.Derivation.DerivationMvpolyAlgHom7
import Proofs.Valuation.ValuationMvpolySubmoduleIff
import Proofs.IntermediateField.IntermediateFieldMvpolyIUnion
import Proofs.General.AuxLemmas685
import Proofs.NumberField.NumberFieldPlaceMvpolyLe47
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq19
import Proofs.Derivation.DerivationMvpolySubmoduleIff3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly59

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294

def auxDef_2396 (g : ℕ) : ℕ := 3 * aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal (aux_sym_8316 g)

def auxDef_4280 (g d : ℕ) : ℕ :=
  auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) (aux_sym_8316 g) d +
    aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal (aux_sym_8316 g) * aux_sym_8316 g * d

theorem aux_lem_12901 : numberFieldMvpolyFinrankDef_121 auxDef_2396 auxDef_4280 :=
  aux_lem_2784 aux_lem_17522 _ _ aux_lem_7357

theorem aux_lem_27570 : numberFieldMvpolyFinrankDef_8 (fun g => auxDef_2396 (aux_sym_8316 g) * aux_sym_8316 g ^ 4)
    fun g d => auxDef_4280 (aux_sym_8316 g) d + auxDef_2396 (aux_sym_8316 g) * aux_sym_8316 g ^ 5 * d :=
  aux_lem_5608 _ _ aux_lem_12901

theorem aux_lem_30463 : intermediateFieldDerivationMvpolyDef_4 :=
  aux_lem_10307 aux_decl_599 aux_lem_1725 (aux_lem_21397 aux_decl_859) aux_lem_3387

theorem aux_lem_12888 : intermediateFieldNumberFieldDerivationDef_2 := aux_lem_28450 (aux_lem_21875 aux_sym_8142)

theorem aux_lem_31509 : auxDef_10677 :=
  aux_lem_32379 _ (aux_lem_20635 (aux_lem_21198 aux_lem_30973) aux_lem_30463 aux_lem_14095 aux_lem_1725
    aux_lem_21288 aux_lem_12888) aux_lem_17522

end aux_sym_5167.AuxNs2305.AuxNs3294
