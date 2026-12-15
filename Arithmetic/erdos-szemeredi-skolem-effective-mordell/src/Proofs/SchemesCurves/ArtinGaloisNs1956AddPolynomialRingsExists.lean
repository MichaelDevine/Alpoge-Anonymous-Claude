import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq

namespace SchemesCurvesNs36.ArtinGaloisNs1956

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F}

noncomputable abbrev IsPolynomialRingsExistsPred102 (A : SchemesCurvesNs602 K) : Scheme.{0} :=
  pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers))

instance : IsIntegral (IsPolynomialRingsExistsPred102 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def schemesCurvesDef_6 (x : spec a ⟶ A.X) : ArtinGaloisNs1088 A a := Additive.ofMul x

theorem schemes_curves_eq_lem_1826 (K : AlgClosureLoc10) : (RingHom.id AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers := rfl

noncomputable def coeffSumDef_2 (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : ArtinGaloisNs1088 A a) :
    Spec (.of Ω) ⟶ IsPolynomialRingsExistsPred102 A :=
  pullback.lift P.artinGaloisDef_16 (specMap e) (by rw [SchemesCurvesNs34.schemes_curves_eq_lem_3556, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ha])

@[reassoc] theorem schemes_curves_eq_lem_216 (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : ArtinGaloisNs1088 A a) :
    coeffSumDef_2 e ha P ≫ pullback.fst _ _ = P.artinGaloisDef_16 := pullback.lift_fst _ _ _

@[reassoc] theorem schemes_curves_eq_lem_1148 (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : ArtinGaloisNs1088 A a) :
    coeffSumDef_2 e ha P ≫ pullback.snd _ _ = specMap e := pullback.lift_snd _ _ _

theorem scheme_eq_lem_82 (R : Type) [CommRing R] : specMap (RingHom.id R) = 𝟙 _ := by simp [specMap]

variable {φ φ' : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers))

noncomputable def matrix_linear_mem_lem_1994 {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap e) :
    spec a ⟶ Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMap a
    rw [reassoc_of% hs, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ha])

end Add

end SchemesCurvesNs36.ArtinGaloisNs1956
