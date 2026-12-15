module
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves540

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Limits TensorProduct

private lemma schemes_curves_eq_lem_1870 {F : Type} [Field F] (A : AbelianVariety F)
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom
      (@algebraMap F Γ(A.toOver.left, W) _ _ (A.schemesCurvesDef_540 W))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top _) hW le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem schemes_curves_eq_lem_234 : SchemesCurvesStruct292 := by
  intro F _ A σ W hW h_analytic_hyp_30
  let := σ.toAlgebra
  let := A.schemesCurvesDef_540 W
  have hint : IsIntegral (pullback A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := A.toOver.hom))
      ℂ _
  let e : Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ)) ≅
      pullback h_analytic_hyp_30.fromSpec (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    (pullbackSpecIso F Γ(A.toOver.left, W) ℂ).symm ≪≫
      pullback.congrHom (schemes_curves_eq_lem_1870 A h_analytic_hyp_30).symm rfl ≪≫
      (pullbackRightPullbackFstIso _ _ _).symm
  have : IsIntegral (Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ))) :=
    isIntegral_of_isOpenImmersion (e.hom ≫ pullback.snd _ _)
  have hd : IsDomain (Γ(A.toOver.left, W) ⊗[F] ℂ) := (affine_isIntegral_iff _).mp this
  exact (Algebra.TensorProduct.comm F ℂ Γ(A.toOver.left, W)).toMulEquiv.isDomain _

end Arithmetic2.AbelianHeights
