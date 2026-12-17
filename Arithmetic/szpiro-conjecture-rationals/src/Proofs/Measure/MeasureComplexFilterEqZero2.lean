module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem complex_eq_zero_lem_46 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : AuxNs4803 f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with h_step_45057
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← h_step_45057] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have h_step_14939 : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [h_step_45057, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have aux_sym_706 : (f : ℍ → ℂ) = 0 := by
      rw [← h_step_14939, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [aux_sym_706, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra aux_sym_8036
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact aux_sym_8036
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, h_step_18726⟩
  exact ⟨ofComplex z, h_step_18726, by rw [ofComplex_apply_of_im_pos hz]⟩

end AuxNs3019
