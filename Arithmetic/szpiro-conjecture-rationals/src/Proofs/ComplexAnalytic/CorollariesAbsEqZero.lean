module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem abs_eq_zero_lem_66 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : CoreArithmeticNs2810 f a) (ha : a 1 ≠ 0) : {τ : ℍ | f τ = 0}.Countable := by
  set F : ℂ → ℂ := (f : ℍ → ℂ) ∘ ofComplex
  have h_eq_hyp_682 : ∀ τ : ℍ, F τ = f τ := fun τ ↦ by simp [F, ofComplex_apply]
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  rcases hF.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected with h0 | coeff_ne_zero_of_val_lem
  ·
    have core_arithmetic_eq_zero_lem_46 : (f : ℍ → ℂ) = 0 := by
      funext τ
      rw [← h_eq_hyp_682]
      exact h0 τ.im_pos
    have h1 := hf 1
    rw [core_arithmetic_eq_zero_lem_46, qExpansion_zero] at h1
    exact absurd (by simpa using h1.symm : (a 1 : ℂ) = 0) (by exact_mod_cast ha)
  ·
    have hdisc : IsDiscrete ({z : ℂ | F z = 0} ∩ {z : ℂ | 0 < z.im}) :=
      isDiscrete_of_codiscreteWithin coeff_ne_zero_of_val_lem
    have h_card_hyp_132 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
    refine (h_card_hyp_132.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa [h_eq_hyp_682] using hτ, τ.im_pos⟩

end Corollaries
