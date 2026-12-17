import Proofs.WittVector.WittMvpolySubmodule29

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5944

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem aux_eq_lem_16167 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : aux_sym_3628 p κ S) (G : AuxStruct4 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem eq_of_witt_lem_14 (h₂ : primeDef_164) (f : ι → ι') (e : κ → κ') (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n))
    (r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (algHomDef_104 K n f).toRingHom (r i))
    (G : AuxStruct4 K fun _ : κ => n) :
    algHomDef_104 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (algHomDef_104 K n e G) := by
  rw [h₂ p K (AuxStruct4 K fun _ : ι' => n) κ κ' n e r' G, aux_eq_lem_16167]
  have aux_sym_8919 : (fun i => r' (e i)) = fun i => WittVector.map (algHomDef_104 K n f).toRingHom (r i) := funext hr
  rw [aux_sym_8919]

end AuxNs5944

open AuxNs5944 in
theorem aux_lem_24976 (h₁ : primeDef_31) (h₂ : primeDef_164) : AuxNs5944 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_step_23409, h_step_36575⟩ := hG
  refine ⟨algHomDef_104 K n e G, ⟨?_, ?_⟩, (eq_of_witt_lem_14 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_step_23409, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_step_36575, rfl⟩
    rw [one_mul] at h
    have hmono : submoduleDef_45 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold submoduleDef_45
      exact restrictSupport_mono K fun a (ha : aux_sym_377 p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
