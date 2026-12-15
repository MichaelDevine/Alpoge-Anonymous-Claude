import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790
variable {p : Fin 6 → ℂ × ℂ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem artin_galois_eq_lem_5200 (e : AlgebraicNumbers →+* ℂ) {K : AlgClosureLoc10} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : CoreArithmeticNs92 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : AlgebraicNumbers →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' AlgebraicNumbers x) := fun x =>
    (ψ.restrictNormal_commutes AlgebraicNumbers x).symm
  exact ⟨⟨(ψ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem artin_galois_eq_lem_5448 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M AlgebraicNumbers)) = e.comp (algebraMap M AlgebraicNumbers) :=
  RingHom.ext fun z => hσ z z.2

end SchemesCurvesNs286.T
