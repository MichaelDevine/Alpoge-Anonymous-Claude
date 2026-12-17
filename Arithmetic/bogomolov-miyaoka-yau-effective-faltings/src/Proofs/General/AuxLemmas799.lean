import Proofs.NumberField.NumberFieldPlaceMatrix21
import Proofs.General.AuxLemmas719
import Proofs.General.AuxLemmas805
import Proofs.General.AuxLemmas862
import Proofs.General.AuxLemmas755
import Proofs.General.AuxLemmas927

namespace aux_sym_5167.AuxNs6225.AuxNs9

theorem aux_lem_9129 (c : AuxNs6291.AuxNs2638) (v : Val.AuxNs263) (d : auxDef_10453) : numberFieldMvpolyDef_4 → numberFieldPlaceMatrixDef_25 :=
  have p := aux_sym_2113
  have m := aux_lem_11025 p
  have k := aux_lem_24908 c p v v.aux_sym_962 m.pole
  have r := AuxNs3882 c p
  aux_lem_19075 p (aux_lem_24306 (aux_lem_15642 p m.split (aux_lem_29468 d)) m.aux_sym_597 m.coords) k.form
    (aux_lem_16115 p m k.form (aux_lem_24016 p) (aux_lem_6354 p k (AuxNs3629 c k.eq)) (aux_lem_20834 p m (aux_lem_32434 p v k.form
      (aux_lem_4205 v m.pole (aux_lem_25734 p v (aux_lem_20709 v)) (aux_lem_26836 v k.form) (AuxNs1522 p r))
      (aux_lem_32947 p k.form (aux_lem_27883 v) (aux_lem_3682 v (aux_lem_20709 v)) (aux_lem_15821 v) (aux_lem_15709 v))
      (aux_lem_26382 v r k.form (aux_lem_12375 v)))) (aux_lem_12187 p (aux_lem_17146 p)))

end aux_sym_5167.AuxNs6225.AuxNs9
