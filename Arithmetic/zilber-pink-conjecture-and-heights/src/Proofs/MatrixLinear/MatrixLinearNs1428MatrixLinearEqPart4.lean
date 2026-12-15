import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

theorem matrix_linear_eq_lem_7254 : MatrixLinearNs352 := by
  intro g Γ 𝔥 N h_step_hyp_39332 hΓ hN z hz
  set ι : AbelianHeightsNs14 g ℝ →ₐ[ℝ] AbelianHeightsNs14 g ℂ := Complex.ofRealAm.mapMatrix
  have h_step_hyp_48298 : ∀ x : AbelianHeightsNs14 g ℝ, ι x = x.map ofReal := fun x => rfl
  have hgen : ∀ a ∈ N, ∀ b ∈ norm_integral_eq_of_measurable_lem 𝔥,
      a.map (Rat.cast : ℚ → ℂ) * b - b * a.map (Rat.cast : ℚ → ℂ) ∈ 𝔥 := by
    intro a ha b hb
    obtain ⟨s, c, hs, hc⟩ := hN a ha
    rw [hc b]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (hΓ γ (hs γ hγ) b hb)
  have h_mem_hyp_2074 : ∀ x ∈ submoduleDef_216 N, ∀ b ∈ norm_integral_eq_of_measurable_lem 𝔥, ι x * b - b * ι x ∈ 𝔥 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have hcast : ι (a.map (Rat.cast : ℚ → ℝ)) = a.map (Rat.cast : ℚ → ℂ) := by
        ext i j
        simp [h_step_hyp_48298]
      rw [hcast]
      exact hgen a ha
    | zero =>
      intro b _
      simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [map_add, add_mul, mul_add]
      convert add_mem (hx b hb) (hy b hb) using 1
      abel
    | smul r x _ hx =>
      intro b hb
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r (hx b hb)
  have h_step_hyp_16176 : ∀ x ∈ submoduleDef_216 N, ι x ∈ norm_integral_eq_of_measurable_lem 𝔥 := by
    intro x hx a ha
    exact h_mem_hyp_2074 x hx a fun c hc => h_step_hyp_39332 a ha c hc
  rw [← h_step_hyp_48298]
  unfold matrix_linear_exists_lem_284 at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [map_sub, map_mul, map_mul]
    exact h_mem_hyp_2074 x hx _ (h_step_hyp_16176 y hy)
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact add_mem h1 h2
  | smul r _ _ h =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r h

end MatrixLinearNs2372.MatrixLinearNs1428
