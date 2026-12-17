import Proofs.General.AuxLemmas797
import Proofs.General.AuxLemmas663
import Proofs.NumberField.NumberFieldFinrankIdealLe8
import Proofs.General.AuxLemmas950
import Proofs.General.AuxLemmas711
import Proofs.NumberField.NumberFieldPlaceMvpoly92
import Proofs.General.AuxLemmas834
import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

namespace aux_sym_5167.AuxNs6225.AuxStruct276

open AuxNs2369

theorem aux_lem_564 : auxDef_10453 := aux_lem_28307 AuxNs436.aux_decl_435.2.1

theorem aux_sym_6569 (g : ℕ) (h : 2 ≤ g) : numberFieldMvpolyFinrankDef_65 g := effectiveShafarevich.aux_sym_6569 h

theorem aux_sym_6791 : Scheme.AuxStruct70 :=
  have a := aux_lem_1585.aux_lem_293 (aux_sym_7389.before aux_lem_20643)
  have b := AuxNs409.aux_lem_2201 aux_decl_887 a aux_sym_7962.aux_sym_279.AuxNs3568
  have s := AuxNs409.aux_sym_7389
  ⟨a.words', a.aux_sym_2001, a.sections', a.aux_sym_5259, a.aux_sym_5962, a.aux_sym_9771, b.fld_113, b.fld_464,
    aux_decl_887.fld_2194 a b.aux_sym_4316, b.powers, b.fld_907, a.aux_sym_6575, a.aux_sym_2939, a.aux_sym_4512,
    a.aux_sym_8123, a.aux_sym_9964, s.fld_2501 b, s.fld_727 b, s.fld_582 b (s.fld_1094 b), s.fld_2331 b⟩

theorem aux_sym_7810 : AuxStruct230 ∧ AuxNs409.derivationAevalDef_3 ∧ AuxNs409.AuxNs257 ∧ AuxNs409.AuxNs1834 ∧ AuxNs409.idealLocalizationDef :=
  have a := aux_sym_7389.before aux_lem_20643
  have b := AuxNs409.aux_lem_2201 aux_decl_887 (aux_lem_1585.aux_lem_293 a) aux_sym_7962.aux_sym_279.AuxNs3568
  have s := AuxNs409.aux_sym_7389
  ⟨a, s.fld_1094 b, s.fld_2501 b, s.fld_727 b, s.fld_965 b⟩

theorem change : algHomDef_38 := aux_sym_9413

end aux_sym_5167.AuxNs6225.AuxStruct276
