import Proofs.NumberField.NumberFieldPlaceMvpolyLe64
import Proofs.NumberField.NumberFieldMvpolyPolyLe49
import Proofs.NumberField.NumberFieldMvpolyPolyLe53
import Proofs.NumberField.NumberFieldMvpolyPolyLe50
import Proofs.NumberField.NumberFieldMvpolyPoly101
import Proofs.NumberField.NumberFieldMvpolyPolyLe43
import Proofs.NumberField.NumberFieldMvpolyPolyLe45
import Proofs.NumberField.NumberFieldMvpolyPolyEqZero6
import Proofs.NumberField.NumberFieldPolyFinrankLe24
import Proofs.Computability.Computable44
import Proofs.NumberField.NumberFieldFinrankLogLe7
import Proofs.NumberField.NumberFieldFinrankExpLe2

namespace aux_sym_5167.aux_sym_10058
open aux_sym_5167.D

theorem aux_lem_15895 {B : ℕ → ℕ} (hB : auxDef_14062 B) : auxDef_6710 (auxDef_11053 B) :=
  aux_lem_30534 _ _ _ _ _ aux_lem_28781 aux_decl_997 aux_lem_27334 aux_lem_29220 aux_lem_24077 aux_lem_1169 hB

theorem aux_lem_7580 {B : ℕ → ℕ} (hB : auxDef_14062 B) :
    aux_sym_2011 fun a N _ => 9 * auxDef_11053 B a N * (auxDef_11053 B a N).factorial :=
  aux_lem_29619 _ aux_lem_15826 (aux_lem_15895 hB)

theorem aux_lem_23873 {B : ℕ → ℕ} (hB : auxDef_14062 B) (hU : AuxNs5932.AuxNs6724)
    (hG : AuxNs5932.numberFieldRingHomAlgHomDef_20) (hC : AuxNs5932.numberFieldMvpolyRingHomDef_3) (hD : AuxNs5932.auxDef_85)
    (hO : AuxNs5932.AuxNs3519) : numberFieldMvpolyRingHomDef_20 (aux_sym_10775 (auxDef_11053 B)) :=
  aux_lem_10464 _ aux_lem_28781 (aux_lem_26280 aux_lem_7116 hU hG hC hD hO)
    (aux_lem_15895 hB)

end aux_sym_5167.aux_sym_10058
