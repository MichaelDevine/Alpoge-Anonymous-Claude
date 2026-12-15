import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36.SchemesCurvesNs34

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj

theorem schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMap g ≫ specMap f = specMap (g.comp f) := by
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem schemes_curves_eq_lem_3556 {A : SchemesCurvesNs602 K} {i : K →+* R} (P : ArtinGaloisNs1088 A i) : P.artinGaloisDef_16 ≫ A.X.hom = specMap i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : AlgClosureLoc10}
end SchemesCurvesNs36.SchemesCurvesNs34
