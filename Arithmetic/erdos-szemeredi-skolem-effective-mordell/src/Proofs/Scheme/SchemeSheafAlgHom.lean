module
public import Proofs.Scheme.SchemeAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778

open CategoryTheory AlgebraicGeometry

public theorem aux_lem_1443 : algHomDef_24 := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (auxDef_6253 𝒩) trivial ≫ 𝒩.aux_sym_7162.stalkMap (genericPoint _) =
      𝒩.aux_sym_7162.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : schemeDef_225 𝒩 z ≫ auxDef_3155 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, schemeDef_225, auxDef_3155, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778
