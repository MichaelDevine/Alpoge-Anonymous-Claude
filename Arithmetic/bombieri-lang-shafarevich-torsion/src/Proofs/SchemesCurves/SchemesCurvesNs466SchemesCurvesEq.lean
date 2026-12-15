module
public import Proofs.SchemesCurves.SchemesCurvesNs466SchemesCurvesStruct186

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
open CategoryTheory AlgebraicGeometry

private lemma schemes_curves_eq_lem_2372 {L : Type} [Field L] (A : AbelianVariety L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.SchemesCurvesStruct8)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.SchemesCurvesStruct8)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem schemes_curves_eq_lem_3138 : SchemesCurvesStruct106 := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.SchemesCurvesStruct8).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.SchemesCurvesStruct8, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [schemes_curves_eq_lem_2372, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs466
