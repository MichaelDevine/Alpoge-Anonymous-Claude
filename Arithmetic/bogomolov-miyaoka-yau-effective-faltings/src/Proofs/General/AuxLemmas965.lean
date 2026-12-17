import Proofs.General.TraceDefs2
import Proofs.General.AuxLemmas828
import Proofs.General.AuxLemmas923
import Proofs.General.AuxLemmas958
import Proofs.General.AuxModule64
import Proofs.General.AuxModule80
import Proofs.General.AuxModule74
import Proofs.General.AuxModule72
import Proofs.General.AuxModule78
import Proofs.General.AuxModule70
import Proofs.General.AuxModule75
import Proofs.General.AuxModule66
import Proofs.General.AuxModule67
import Proofs.General.AuxModule68
import Proofs.General.AuxModule60

namespace aux_sym_5167.AuxNs6291

theorem aux_sym_97 : AuxNs338 :=
  ⟨aux_lem_20052, aux_lem_9708, fun c a => (AuxNs6813.done c a).2.2, aux_sym_141.done, AuxNs6143.done, AuxNs2339.done,
    fun G _ _ _ => ⟨(AuxNs6813.done G.aux_sym_5632 G.fld_761).2.1, (AuxNs6813.done G.aux_sym_5632 G.fld_761).1⟩, AuxNs253.done, Height.done,
    AuxNs417.done, AuxNs3879.done, Pair.done, AuxNs4657.done⟩

theorem aux_lem_220 : aux_decl_618 := aux_sym_97.aux_lem_220

open AuxNs4657 in
theorem aux_sym_6199 : AuxNs395.AuxStruct41 :=
  have c := aux_lem_20052
  have p := aux_lem_220.pairing
  have a := aux_lem_25362 c
  have e : auxDef_7923 := ⟨a, aux_lem_22413 c a, aux_lem_27060 c a (aux_lem_22413 c a), aux_lem_6918 c aux_lem_32047 a⟩
  ⟨c, p, aux_lem_32047, aux_lem_2239 c, e, aux_lem_1787 c, aux_lem_11213 e, aux_sym_808 c aux_decl_552, aux_lem_22714 c p, aux_lem_32274 c p,
    aux_lem_24210 (aux_lem_8519 c aux_lem_32047 e) (aux_lem_1787 c), aux_lem_16184⟩

theorem aux_lem_5 : AuxNs395.finrankDef_39 ∧ AuxNs395.finrankAlgHomComplexDef ∧ AuxNs395.intermediateFieldFinrankComplexDef ∧ auxDef_4237 := AuxNs395.done aux_sym_6199 aux_lem_220.bound

end aux_sym_5167.AuxNs6291
