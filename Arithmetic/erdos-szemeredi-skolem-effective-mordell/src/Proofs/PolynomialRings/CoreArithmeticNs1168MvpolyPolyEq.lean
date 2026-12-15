import Proofs.SchemesCurves.PolynomialRingsNs410SchemesCurvesNs44
import Proofs.ArtinGalois.PolynomialRingsNs410Congr
import Proofs.WittSubspace.PolynomialRingsNs410MatrixLinearEq
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace CoreArithmeticNs1168

open ArtinGaloisNs790
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : AlgebraicNumbers →+* Ω}
variable [IsAlgClosed Ω]

theorem mvpoly_poly_eq_lem_1368 [Algebra AlgebraicNumbers Ω] {s : Set Ω} (hs : IsTranscendenceBasis AlgebraicNumbers ((↑) : s → Ω))
    (τ : MvPolynomial s AlgebraicNumbers ≃+* MvPolynomial s AlgebraicNumbers) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem convex_measure_nonempty_lem (e : AlgebraicNumbers →+* Ω) (σ : RingAut AlgebraicNumbers) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis AlgebraicNumbers Ω
  obtain ⟨ψ, h⟩ := mvpoly_poly_eq_lem_1368 hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end CoreArithmeticNs1168
