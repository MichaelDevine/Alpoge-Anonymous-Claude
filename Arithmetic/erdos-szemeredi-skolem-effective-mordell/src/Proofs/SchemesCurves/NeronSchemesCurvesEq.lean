module
public import Proofs.SchemesCurves.SchemesCurvesNs466SchemeEq30

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry

private lemma schemes_curves_eq_lem_2372 {L : Type} [Field L] (A : AbelianVariety L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.SchemesCurvesStruct8)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.SchemesCurvesStruct8)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem schemes_curves_eq_lem_908 : IsAbelianHeightsExistsPred200 := by
  intro L R _ _ _ _ _ _ _ _ A 𝒩 hP O hO
  have hV : ValuativeCriterion.Existence 𝒩.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) 𝒩.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : R →+* O := ((algebraMap L A.SchemesCurvesStruct8).comp (algebraMap R L)).codRestrict O hO
  let Q : ValuativeCommSq 𝒩.hom :=
    { R := O, K := A.SchemesCurvesStruct8, i₁ := A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic,
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, schemes_curves_eq_lem_2372]
        simp only [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨l⟩ := (hV Q).exists_lift
  obtain ⟨z, hz⟩ := SchemesCurvesNs466.schemes_curves_le_lem_464 L R A 𝒩 O O.subtype l.l l.fac_left
  exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end Arithmetic2.AbelianHeights.Neron
