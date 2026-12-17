import Proofs.General.AuxLemmas1245
import Proofs.Norm.ComplexNormListEq
import Proofs.MvPolynomial.MvpolyPolyRingHom70
import Proofs.MvPolynomial.MvpolyMatrixAlgHom9

namespace aux_sym_5167.AuxNs288.AuxNs3954
open aux_sym_5167.AuxNs288.AuxNs4518

theorem sector_degreeTwo : DegreeTwoInternal := by
  have n := AuxNs3840.aux_sym_7389
  have h := AuxNs4518.aux_sym_7389
  have c := h.aux_sym_1072 aux_sym_211
  have d := h.aux_sym_2851 h.aux_sym_4165
  have a := h.aux_sym_5540 h.aux_sym_4165
  have g := h.aux_sym_10241 c h.aux_sym_10739 h.aux_sym_4962 d
  have aux_sym_4919 := h.aux_sym_6880 c h.aux_sym_10739 d h.aux_sym_1330
  have aux_sym_3644 := h.aux_sym_3796 c h.aux_sym_10739 h.aux_sym_1330 (h.aux_sym_4941 c) h.aux_sym_5714
  have t := h.aux_sym_1788 h.aux_sym_10590 h.transport h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6625 g
    (h.aux_sym_6626 c h.aux_sym_10739 h.aux_sym_4962 d h.aux_sym_4767 h.aux_sym_9108) aux_sym_4919 h.aux_sym_9655 aux_sym_3644 h.aux_sym_7361
  have s := h.aux_sym_817 h.aux_sym_10590 h.transport (h.aux_sym_10443 h.aux_sym_4165) t
    (h.aux_sym_563 h.aux_sym_10590 h.transport h.aux_sym_9961) h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6122
  have m := h.aux_sym_8357 h.aux_sym_10590 a h.aux_sym_1182 h.transport s
    (h.aux_sym_1235 h.aux_sym_10590 (h.aux_sym_5856 a) h.aux_sym_1182 h.aux_sym_2817 s)
  have o := (h.aux_sym_10203 h.transport).1
  exact aux_lem_28799 aux_sym_23 (aux_lem_16349 h.aux_sym_10734 (aux_lem_17719 h.aux_sym_10590 h.transport
    (n.aux_sym_8428 h.transport m) (n.aux_sym_9550 (n.aux_sym_5502 h.aux_sym_4165) h.aux_sym_6625 g aux_sym_4919 h.aux_sym_9655 aux_sym_3644) o
    (h.aux_sym_9476 h.aux_sym_4962 h.aux_sym_10690 (h.aux_sym_494 h.aux_sym_2957)) h.aux_sym_3271)
    (aux_lem_15064 (h.aux_sym_4463 aux_sym_3671 h.aux_sym_4962 h.parameter h.aux_sym_9341)))

end aux_sym_5167.AuxNs288.AuxNs3954
