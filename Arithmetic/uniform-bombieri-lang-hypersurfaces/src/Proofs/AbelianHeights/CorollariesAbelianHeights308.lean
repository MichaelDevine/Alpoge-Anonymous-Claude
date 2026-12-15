module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart38
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNe

@[expose] public section

namespace Corollaries

theorem abelian_heights_prop_lem_308 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : IsAbelianHeightsExistsPred54 W σ) : IsAbelianHeightsExistsPred52 W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := abelian_heights_ne_zero_lem_386 hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have h_step_hyp_7594 : L₂.lattice = L₁.lattice :=
    abelian_heights_eq_lem_48 (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => h_step_hyp_7594 ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end Corollaries
