import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain ArtinGaloisNs790
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : AlgClosureLoc10}

def SchemesCurvesNs918 {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B) : Prop :=
  ∃ f : pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F AlgebraicNumbers) ∧
    ∀ (P : CoreArithmeticNs1034 A) (s : Spec (.of AlgebraicNumbers) ⟶ pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers))),
      s ≫ pullback.fst _ _ = P.artinGaloisDef_16 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).artinGaloisDef_16 = s ≫ f

structure SchemesCurvesStruct148 {A B : SchemesCurvesNs602 K} (φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B) : Prop where
  alg : SchemesCurvesNs918 φ
  smul : ∀ (g : CoreArithmeticNs92 K) P, φ (g • P) = g • φ P

attribute [instance] CoreArithmeticNs40.prime

variable [NumberField K]
end SchemesCurvesNs36
