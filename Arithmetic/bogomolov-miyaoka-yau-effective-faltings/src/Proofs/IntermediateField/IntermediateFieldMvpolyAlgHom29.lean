import Proofs.General.AuxDefs36

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry IntermediateField AuxNs409

open MvPolynomial in
theorem aux_lem_1745 : auxDef_7694 := fun _ K _ _ _ k α h => by
  obtain ⟨s, hs, aux_sym_6589⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {α})
    ((algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ aux_sym_6589
  let τ (i : ℕ) : MvPolynomial s k ≃ₐ[k] MvPolynomial s k := .ofAlgHom (aeval fun j => .X j + i)
    (aeval fun j => .X j - i) (algHom_ext fun j => by simp) (algHom_ext fun j => by simp)
  let σ (i) := IsAlgClosure.equivOfEquiv K K ((aux_sym_6589.1.aevalEquiv.symm.trans (τ i)).trans aux_sym_6589.1.aevalEquiv).toRingEquiv
  have e (i p) : σ i (aeval (↑) p) = aeval (↑) (τ i p) := by
    rw [← aux_sym_6589.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← aux_sym_6589.1.algebraMap_aevalEquiv]
    simp
  have e' (i) : σ i α = α + i := by simpa [τ] using e i (.X ⟨α, hs rfl⟩)
  exact ⟨σ, fun i l c => by simpa [e'] using c, fun i a ha =>
    show σ i (algebraMap k K ⟨a, ha⟩) = algebraMap k K ⟨a, ha⟩ by simpa [τ] using e i (C ⟨a, ha⟩)⟩

end aux_sym_5167.AuxNs2369.aux_sym_126
