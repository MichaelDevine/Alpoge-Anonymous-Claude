module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def schemesCurvesDef_76 (L : Type) [Field L] : AbelianVariety L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def schemesCurvesDef_340 (L R : Type) [Field L] [CommRing R] [Algebra R L] : SchemesCurvesNs618 (schemesCurvesDef_76 L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  quasiCompact := inferInstance
  generic := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem convexMeasureDef_638 : ConvexMeasureNs34 := fun L R _ _ _ => by
  refine ⟨_, schemesCurvesDef_340 L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end Arithmetic2.AbelianHeights.Neron
