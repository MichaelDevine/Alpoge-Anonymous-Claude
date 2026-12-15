import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace CoreArithmeticNs1168

open ArtinGaloisNs790
variable {p : ℕ} [Fact p.Prime]

theorem artin_galois_eq_lem_3958 {Ω : Type} [Field Ω] [CharZero Ω] (e e' : AlgebraicNumbers →+* Ω) :
    ∃ σ : RingAut AlgebraicNumbers, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers Ω := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' AlgebraicNumbers).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes AlgebraicNumbers z⟩

end CoreArithmeticNs1168
