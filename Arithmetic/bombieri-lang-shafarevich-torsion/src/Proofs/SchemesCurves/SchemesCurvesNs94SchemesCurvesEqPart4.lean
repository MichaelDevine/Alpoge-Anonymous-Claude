module
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurves404

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94

open CategoryTheory AlgebraicGeometry

public theorem schemes_curves_eq_lem_146 : SchemesCurvesStruct24 := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (schemesCurvesDef_404 𝒩) trivial ≫ 𝒩.generic.stalkMap (genericPoint _) =
      𝒩.generic.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : schemeDef_226 𝒩 z ≫ schemesCurvesDef_208 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, schemeDef_226, schemesCurvesDef_208, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94
