import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs2092

open AuxNs1944
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : aux_sym_4014 →+* Ω}
variable [IsAlgClosed Ω]

theorem mvpoly_aeval_eq_of_ring_hom_lem_6 [Algebra aux_sym_4014 Ω] {s : Set Ω} (hs : IsTranscendenceBasis aux_sym_4014 ((↑) : s → Ω))
    (τ : MvPolynomial s aux_sym_4014 ≃+* MvPolynomial s aux_sym_4014) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem aux_lem_131 (e : aux_sym_4014 →+* Ω) (σ : RingAut aux_sym_4014) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis aux_sym_4014 Ω
  obtain ⟨ψ, h⟩ := mvpoly_aeval_eq_of_ring_hom_lem_6 hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end AuxNs2092
