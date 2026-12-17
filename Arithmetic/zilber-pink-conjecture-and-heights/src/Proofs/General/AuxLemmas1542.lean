import Proofs.Matrix.MatrixIdealLocalRing11
import Proofs.Padic.PadicMatrixDet

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4504.X
theorem aux_sym_7974 (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840) (aux_sym_3546 : aux_sym_10863) : aux_sym_9184 aux_sym_6224 := aux_sym_4472.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := aux_eq_lem_9693 f; let ⟨v, u, t⟩ := B.eq_of_matrix_lem_217 s f.2.1 (B.aux_iff_lem_91.1 (B.aux_mem_lem_2759 h3 aux_sym_9735 aux_sym_3150 m))
  ⟨v, B.aux_sym_9453 aux_sym_3546 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩
variable (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (w : auxDef_6781)
include ty nat aux_sym_7426 fb w
theorem aux_lem_33334 : idealRingHomCoprimeDef_3 := aux_sym_3306 (aux_decl_203 ty nat aux_sym_7426 fb w)
theorem aux_lem_13169 : auxDef_3558 := aux_decl_33 (aux_decl_203 ty nat aux_sym_7426 fb w)
theorem aux_lem_20221 (aux_sym_6857 : localRingSubringDef) : auxDef_12687 → auxDef_996 → auxDef_8688 := aux_sym_400 (aux_decl_203 ty nat aux_sym_7426 fb w) (aux_lem_13167 w aux_sym_6857)
variable (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_10) (aux_sym_3553 : ringHomDef_171)
include aux_sym_1486 aux_sym_445 aux_sym_3553
theorem aux_lem_19933 : ringHomCoprimeDef := aux_lem_1467 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553
variable (aux_sym_8492 : idealRingHomCoprimeDef_2) (aux_sym_6011 : idealDef_100) (den : auxDef_10915)
include aux_sym_8492 aux_sym_6011 den
theorem aux_lem_32551 : coprimeDef_28 := aux_lem_14513 (aux_lem_23139 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den)
theorem aux_lem_13660 : auxDef_5456 → coprimeDef_8 := aux_sym_10689 (aux_lem_23139 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den)
theorem aux_lem_26088 : auxDef_5456 → auxDef_12687 → auxDef_996 → auxDef_14198 → auxDef_11859 := aux_sym_10338 (aux_lem_23139 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den)
theorem aux_lem_15151 (exs : auxDef_5456) (aux_sym_847 : auxDef_996) (aux_sym_6857 : localRingSubringDef) (aut : aux_sym_5566.auxDef_11238) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : auxDef_10840) (aux_sym_3546 : aux_sym_10863) : auxDef_1890 :=
  tow (aux_lem_23139 (aux_lem_26170 (aux_decl_203 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den) exs aux_sym_847 (aux_lem_13167 w aux_sym_6857) (aux_sym_6495 (aux_decl_203 ty nat aux_sym_7426 fb w) aut) (aux_sym_7974 aux_sym_9735 aux_sym_3150 aux_sym_3546)

end aux_sym_6671.aux_sym_4504.X
