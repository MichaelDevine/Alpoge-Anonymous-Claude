import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs1050

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem witt_eq_lem_238 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : ArtinGaloisNs1088 p κ S) (G : CoreArithmeticNs16 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem witt_subspace_eq_of_witt_lem_38 (h₂ : IsPrimeEqPred114) (f : ι → ι') (e : κ → κ') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n))
    (r' : ArtinGaloisNs1088 p κ' (CoreArithmeticNs16 K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i))
    (G : CoreArithmeticNs16 K fun _ : κ => n) :
    wittSubspaceDef_466 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (wittSubspaceDef_466 K n e G) := by
  rw [h₂ p K (CoreArithmeticNs16 K fun _ : ι' => n) κ κ' n e r' G, witt_eq_lem_238]
  have core_arithmetic_eq_of_has_deriv_lem_2 : (fun i => r' (e i)) = fun i => WittVector.map (wittSubspaceDef_466 K n f).toRingHom (r i) := funext hr
  rw [core_arithmetic_eq_of_has_deriv_lem_2]

end WittSubspaceNs1050

open WittSubspaceNs1050 in
theorem witt_subspace_eq_lem_2678 (h₁ : IsPrimeLePred28) (h₂ : IsPrimeEqPred114) : WittSubspaceNs1050 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_step_hyp_26470, h_step_hyp_41426⟩ := hG
  refine ⟨wittSubspaceDef_466 K n e G, ⟨?_, ?_⟩, (witt_subspace_eq_of_witt_lem_38 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_step_hyp_26470, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_step_hyp_41426, rfl⟩
    rw [one_mul] at h
    have hmono : IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold IsSubmoduleAbsLePred
      exact restrictSupport_mono K fun a (ha : deg_ne_lem p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
