module
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassComplexNhdsNe

@[expose] public section

namespace AuxNs3019

theorem of_weierstrass_number_field_lem_8 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : weierstrassRingHomComplexDef_4 W σ) : weierstrassRingHomComplexDef_3 W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := aux_lem_33084 hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have h_step_6662 : L₂.lattice = L₁.lattice :=
    aux_eq_lem_399 (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => h_step_6662 ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end AuxNs3019
