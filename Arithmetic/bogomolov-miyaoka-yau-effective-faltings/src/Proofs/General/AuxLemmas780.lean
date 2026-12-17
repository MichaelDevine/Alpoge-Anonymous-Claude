import Proofs.NumberField.NumberFieldFinrankLog25
import Proofs.NumberField.NumberFieldPlaceFinrankLe40
import Proofs.WittVector.WittMvpolySubmodule67
import Proofs.NumberField.NumberFieldMvpolySubmodule6
import Proofs.WittVector.WittMvpolyMatrixLe3
import Proofs.NumberField.NumberFieldPlaceMvpolyLe46
import Proofs.WittVector.WittNumberFieldMvpolyLe5
import Proofs.NumberField.NumberFieldMvpolySubmodule7
import Proofs.NumberField.NumberFieldPlaceFinrankLe55
import Proofs.NumberField.NumberFieldPlaceFinrankIff5
import Proofs.NumberField.NumberFieldPlaceFinrankLe39
import Proofs.NumberField.NumberFieldPlaceValuation7
import Proofs.WittVector.WittNumberFieldPlace10
import Proofs.NumberField.NumberFieldFinrankLogEq
import Proofs.General.AuxEqLemmas17
import Proofs.Computability.Computable48
import Proofs.NumberField.NumberFieldFinrankLt
import Proofs.NumberField.NumberFieldPlaceFinrank5
import Proofs.NumberField.NumberFieldPlaceProd

namespace aux_sym_5167.Flat.One
open aux_sym_5167.aux_sym_10058

theorem aux_sym_7389 : AuxNs5867 where
  line := aux_lem_23528
  extend := aux_lem_26063
  first := aux_lem_21770
  second := aux_lem_9640
  values := aux_lem_12734
  formula := aux_lem_22781
  aux_sym_6556 := aux_lem_32158
  base := aux_sym_1809
  finite := aux_lem_20764
  infinite := aux_lem_28047
  aux_sym_10018 := aux_lem_20270
  cover := aux_lem_17676
  slope := aux_lem_13901

theorem aux_lem_28208 (aux_sym_2185 : auxDef_7103) (h : AuxStruct58) (aux_sym_4647 : AuxNs21.auxDef_2882) :
    SlopeOneExplicit2 :=
  of_coeff_lem_4 aux_lem_20245 (aux_lem_29346 h aux_sym_7389 aux_sym_4647 aux_lem_26868 aux_lem_30585 aux_lem_1296
    (AuxNs477.AuxNs306.aux_lem_19435 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.AuxNs6720.auxDef_154; omega) 2))) aux_sym_2185)

end aux_sym_5167.Flat.One
