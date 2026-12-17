import Proofs.General.AuxLemmas1687
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomSubalgebra2
import Proofs.Polynomial.PolyPowerSeriesMatrix10
import Proofs.Matrix.MatrixPrimeFinset2
import Proofs.Matrix.MatrixLocalRingPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4504.AuxNs3979
open X aux_sym_6424
variable (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (w : auxDef_6781)
include ty aux_sym_7426 fb
theorem aux_lem_2723 : idealDef_6 → idealRingHomCoprimeDef_4 := aux_lem_18442 (aux_lem_32683 ty fb aux_sym_7426)
include nat w
theorem aux_lem_2289 : auxDef_12291 → auxDef_7733 → auxDef_13819 → auxDef_715 → ringHomDef_84 → ringHomDef_53 → auxDef_6225 → auxDef_7071 → auxDef_9081 → auxDef_6333 → auxDef_10864 → auxDef_14103 → auxDef_1361 := aux_lem_13094 (aux_lem_14530 ty nat aux_sym_7426 fb w)
variable (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_8)
include aux_sym_1486 aux_sym_445
theorem aux_lem_31387 (cp : auxDef_13510) : powerSeriesRingHomDef → auxDef_7071 := aux_lem_3787 (aux_lem_1647 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) (aux_lem_32683 ty fb aux_sym_7426) aux_sym_1486 cp)
theorem aux_lem_1910 (cp : auxDef_13510) : auxDef_715 → idealCoprimeDef_2 → auxDef_9081 := aux_lem_20742 (aux_lem_1647 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) (aux_lem_32683 ty fb aux_sym_7426) aux_sym_1486 cp)
theorem aux_lem_9577 (aux_sym_3553 : ringHomDef_166) (aux_sym_8492 : idealRingHomCoprimeDef_4) (aux_sym_6011 : idealDef_6) (den : auxDef_7667) (aux_sym_6857 : localRingSubringDef_2) (aut : aux_sym_5566.localRingSubringFinsetDef) : auxDef_715 → auxDef_8135 → idealDef_93 → coprimeDef :=
  aux_lem_32458 (aux_lem_28719 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den) (aux_lem_16978 w aux_sym_6857) (aux_lem_15568 (aux_lem_14530 ty nat aux_sym_7426 fb w) aut)
end aux_sym_6671.aux_sym_4504.AuxNs3979
