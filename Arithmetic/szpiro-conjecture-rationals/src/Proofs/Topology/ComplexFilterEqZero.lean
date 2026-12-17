module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem aux_eq_zero_lem_421 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : AuxNs4803 f a) (ha : a 1 ≠ 0) : {τ : ℍ | f τ = 0}.Countable := by
  set F : ℂ → ℂ := (f : ℍ → ℂ) ∘ ofComplex
  have h_step_4180 : ∀ τ : ℍ, F τ = f τ := fun τ ↦ by simp [F, ofComplex_apply]
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  rcases hF.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected with h0 | aux_sym_8036
  ·
    have aux_sym_706 : (f : ℍ → ℂ) = 0 := by
      funext τ
      rw [← h_step_4180]
      exact h0 τ.im_pos
    have h1 := hf 1
    rw [aux_sym_706, qExpansion_zero] at h1
    exact absurd (by simpa using h1.symm : (a 1 : ℂ) = 0) (by exact_mod_cast ha)
  ·
    have hdisc : IsDiscrete ({z : ℂ | F z = 0} ∩ {z : ℂ | 0 < z.im}) :=
      isDiscrete_of_codiscreteWithin aux_sym_8036
    have h_step_40890 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
    refine (h_step_40890.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa [h_step_4180] using hτ, τ.im_pos⟩

end AuxNs3019
