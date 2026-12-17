import Proofs.NumberField.NumberFieldMvpolyRingHom13

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial AuxNs3019.AuxNs3294

theorem aux_lem_6685 : auxDef_2400 := by
  intro ext embeds h_step_48402 aux_sym_10633 K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, h_step_206, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_step_39170, hφ, h0, hΛ, h_step_8686⟩ := embeds K r (Fin n) ρ hρ T h_step_206 G.t X
  obtain ⟨H, span, closed, hH⟩ := h_step_48402 K r' (Fin n') ρ' h_step_39170 T' o e h0 ω h hΛ h_step_8686
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.aux_sym_3628 R),
      (ψ' S (T'.map f P)).toMul.left = schemeRingHomDef_27 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, h_step_40667⟩, h_step_26491⟩ := aux_sym_10633 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_step_47537⟩ := hH aux_sym_335
  refine ⟨r', n', c, ρ', ω, H, (ψ' aux_sym_335).symm.trans eL, h_step_39170, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, h_step_47537, h_step_40667, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, h_step_47735, hσ⟩ := h_step_26491 X hX
    refine ⟨n'', σ, h_step_47735, fun P => ?_⟩
    have hQ := (h_step_47537 ((ψ' aux_sym_335).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' aux_sym_335).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' aux_sym_335).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end AuxNs4536.AuxNs1624
