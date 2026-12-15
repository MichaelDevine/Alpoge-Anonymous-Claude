import Proofs.CoreArithmetic.CoreArithmeticUnitPart5
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36.SchemesCurvesNs34

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : AlgClosureLoc10}

theorem schemes_curves_eq_lem_2218 {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} : SchemesCurvesNs918 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMap (algebraMap K AlgebraicNumbers)) ≫ specMap (algebraMap F AlgebraicNumbers))
      ⟶ B.X, ∀ (P : CoreArithmeticNs1034 A) (s : spec (algebraMap F AlgebraicNumbers) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.artinGaloisDef_16 → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end SchemesCurvesNs36.SchemesCurvesNs34
