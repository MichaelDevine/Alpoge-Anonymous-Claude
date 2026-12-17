import Proofs.General.AuxLemmas1542
import Proofs.Matrix.MatrixPrimeFinset3
import Proofs.Matrix.MatrixRingHomSubalgebra
import Proofs.Polynomial.PolyPowerSeriesMatrix9

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4504.AuxNs3979
open X aux_sym_6424
variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (w : auxDef_6781)
include ty aux_sym_7426 fb
theorem aux_lem_2565 : idealDef_100 → idealRingHomCoprimeDef_2 := aux_sym_8492 (aux_lem_14909 ty fb aux_sym_7426)
include nat w
theorem aux_lem_22861 : auxDef_8735 → auxDef_721 → auxDef_7544 → auxDef_996 → ringHomDef_156 → auxDef_8688 → auxDef_1890 → auxDef_3591 → auxDef_5913 → auxDef_11859 → auxDef_13654 → auxDef_7501 → auxDef_4256 := aux_sym_886 (aux_decl_203 ty nat aux_sym_7426 fb w)
variable (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_10)
include aux_sym_1486 aux_sym_445
theorem aux_lem_26976 (cp : auxDef_13510) : aux_sym_7009 → auxDef_3591 := aux_sym_5076 (aux_sym_8598 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) (aux_lem_14909 ty fb aux_sym_7426) aux_sym_1486 cp)
theorem aux_lem_4867 (cp : auxDef_13510) : auxDef_996 → idealCoprimeDef → auxDef_5913 := aux_sym_8472 (aux_sym_8598 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) (aux_lem_14909 ty fb aux_sym_7426) aux_sym_1486 cp)
theorem aux_lem_10583 (aux_sym_3553 : ringHomDef_171) (aux_sym_8492 : idealRingHomCoprimeDef_2) (aux_sym_6011 : idealDef_100) (den : auxDef_10915) (aux_sym_6857 : localRingSubringDef) (aut : aux_sym_5566.auxDef_11238) : auxDef_996 → auxDef_8135 → idealDef_74 → auxDef_5456 :=
  aux_lem_306 (aux_lem_23139 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den) (aux_lem_13167 w aux_sym_6857) (aux_sym_6495 (aux_decl_203 ty nat aux_sym_7426 fb w) aut)

end aux_sym_6671.aux_sym_4504.AuxNs3979
