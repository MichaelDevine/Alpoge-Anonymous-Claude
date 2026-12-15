import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36

open NumberField IsDedekindDomain ArtinGaloisNs790 Height

def IsSurjNeZeroPred : Prop :=
  ∀ (K : AlgClosureLoc10) (A : SchemesCurvesNs602 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := CoreArithmeticNs1034 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := CoreArithmeticNs1034 A) n).ker = n ^ (2 * dim A)

end SchemesCurvesNs36
