import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36ComplexAnalyticNs64
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesStruct78

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ArtinGaloisNs790
variable {K F : AlgClosureLoc10}

def IsSchemesCurvesExistsPred142 : Prop :=
  ∀ (K : AlgClosureLoc10) (X : SchemesCurvesNs602 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ ArtinGaloisNs1088 X σ), SchemesCurvesStruct78 t u →
    ∃ v : (Fin (dim X) → ℂ) →+ ArtinGaloisNs1088 X τ, SchemesCurvesStruct78 t v

end SchemesCurvesNs36
