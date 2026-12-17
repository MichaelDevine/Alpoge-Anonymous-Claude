import Proofs.General.AuxLemmas1542
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Padic.PadicMatrixDet10
import Proofs.Matrix.MatrixIdealLocalRing17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4504.X
theorem aux_lem_14625 (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 7)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) aux_sym_6224 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( aux_lt_lem_1008.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := aux_eq_lem_9693 f; let ⟨v, u, t⟩ := B.eq_of_matrix_lem_217 s f.2.1 (B.aux_iff_lem_91.1 (B.aux_mem_lem_2015 h3 aux_sym_9735 aux_sym_3150 m))
  ⟨v, B.complex_le_lem_47 aux_sym_3546 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩)
variable (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (w : auxDef_6781)
include ty nat aux_sym_7426 fb w
theorem aux_lem_5690 : idealRingHomCoprimeDef := aux_lem_3399 (aux_lem_14530 ty nat aux_sym_7426 fb w)
theorem aux_lem_14222 (aux_sym_6857 : localRingSubringDef_2) : auxDef_6625 → auxDef_715 → ringHomDef_53 := aux_lem_3928 (aux_lem_14530 ty nat aux_sym_7426 fb w) (aux_lem_16978 w aux_sym_6857)
variable (aux_sym_1486 : powerSeriesIdealRingHomDef) (aux_sym_445 : idealRingHomDef_8) (aux_sym_3553 : ringHomDef_166)
include aux_sym_1486 aux_sym_445 aux_sym_3553
variable (aux_sym_8492 : idealRingHomCoprimeDef_4) (aux_sym_6011 : idealDef_6) (den : auxDef_7667)
include aux_sym_8492 aux_sym_6011 den
theorem aux_lem_10230 : coprimeDef → coprimeDef_16 := aux_lem_30362 (aux_lem_28719 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den)
theorem aux_lem_11486 : coprimeDef → auxDef_6625 → auxDef_715 → coprimeDef_27 → auxDef_6333 := aux_lem_19478 (aux_lem_28719 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den)
theorem aux_lem_19272 (exs : coprimeDef) (aux_sym_847 : auxDef_715) (aux_sym_6857 : localRingSubringDef_2) (aut : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) : auxDef_6225 :=
  aux_lem_16027 (aux_lem_28719 (aux_lem_15317 (aux_lem_14530 ty nat aux_sym_7426 fb w) aux_sym_1486 aux_sym_445) aux_sym_3553 aux_sym_8492 aux_sym_6011 den) exs aux_sym_847 (aux_lem_16978 w aux_sym_6857) (aux_lem_15568 (aux_lem_14530 ty nat aux_sym_7426 fb w) aut) (aux_lem_14625 aux_sym_9735 aux_sym_3150 aux_sym_3546)
end aux_sym_6671.aux_sym_4504.X
