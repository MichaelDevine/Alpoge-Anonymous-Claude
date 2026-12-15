import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.PolynomialRings.PolynomialRingsNs922PolynomialRingsExists

namespace CoreArithmeticNs1462.CoreArithmeticNs2300

open SchemesCurvesNs36 Matrix Complex Filter Topology Polynomial
open PolynomialRingsNs922 (IsPolynomialRingsExistsPred456)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure CoreArithmeticNs40 (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  combinatorics_graph_eq_lem_462 : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, IsPolynomialRingsExistsPred456 (f z) (f w) ↔ π z = π w
  core_arithmetic_eq_lem_19028 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  matrix_linear_exists_lem_198 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def IsSubmoduleSubmoduleExistsPred2 (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end CoreArithmeticNs1462.CoreArithmeticNs2300
