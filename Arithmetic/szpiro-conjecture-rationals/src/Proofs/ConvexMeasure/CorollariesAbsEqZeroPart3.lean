module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem abs_eq_zero_lem_352 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : CoreArithmeticNs2810 f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with h_step_hyp_50890
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← h_step_hyp_50890] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have h_step_hyp_16948 : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [h_step_hyp_50890, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have core_arithmetic_eq_zero_lem_46 : (f : ℍ → ℂ) = 0 := by
      rw [← h_step_hyp_16948, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [core_arithmetic_eq_zero_lem_46, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra coeff_ne_zero_of_val_lem
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact coeff_ne_zero_of_val_lem
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, h_step_hyp_21172⟩
  exact ⟨ofComplex z, h_step_hyp_21172, by rw [ofComplex_apply_of_im_pos hz]⟩

end Corollaries
