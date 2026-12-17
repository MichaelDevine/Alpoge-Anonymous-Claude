module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs2229

theorem dist_le_lem_102 {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (h_step_11691 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ aux_sym_4990 ∈ C, f aux_sym_4990 ≤ B + 1 ∧ s * dist aux_sym_4990 S₀ ≤ B + 1 ∧ ∀ u ∈ C, f aux_sym_4990 - 1 - s * dist u aux_sym_4990 ≤ f u := by
  have aux_sym_8036 : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, h_step_11691, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨aux_sym_4990, h_step_52683, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt aux_sym_8036 (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ h_step_11691
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist aux_sym_4990 S₀ := mul_nonneg hs.le dist_nonneg
  have aux_sym_3593 := hf aux_sym_4990 h_step_52683
  refine ⟨aux_sym_4990, h_step_52683, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have aux_sym_9805 : dist u S₀ ≤ dist u aux_sym_4990 + dist aux_sym_4990 S₀ := dist_triangle u aux_sym_4990 S₀
  have := mul_le_mul_of_nonneg_left aux_sym_9805 hs.le
  linarith

end aux_sym_9833.Field.AuxNs2229
