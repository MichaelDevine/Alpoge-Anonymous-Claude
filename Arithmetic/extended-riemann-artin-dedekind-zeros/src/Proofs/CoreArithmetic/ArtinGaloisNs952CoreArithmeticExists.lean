module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs952

theorem core_arithmetic_exists_lem_380 {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (h_eq_hyp_2056 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ MatrixLinearNs1282 ∈ C, f MatrixLinearNs1282 ≤ B + 1 ∧ s * dist MatrixLinearNs1282 S₀ ≤ B + 1 ∧ ∀ u ∈ C, f MatrixLinearNs1282 - 1 - s * dist u MatrixLinearNs1282 ≤ f u := by
  have coeff_ne_zero_of_val_lem : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, h_eq_hyp_2056, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨MatrixLinearNs1282, h_mem_hyp_4102, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt coeff_ne_zero_of_val_lem (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ h_eq_hyp_2056
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist MatrixLinearNs1282 S₀ := mul_nonneg hs.le dist_nonneg
  have artin_galois_exists_lem_314 := hf MatrixLinearNs1282 h_mem_hyp_4102
  refine ⟨MatrixLinearNs1282, h_mem_hyp_4102, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have det_eq_lem_342 : dist u S₀ ≤ dist u MatrixLinearNs1282 + dist MatrixLinearNs1282 S₀ := dist_triangle u MatrixLinearNs1282 S₀
  have := mul_le_mul_of_nonneg_left det_eq_lem_342 hs.le
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs952
