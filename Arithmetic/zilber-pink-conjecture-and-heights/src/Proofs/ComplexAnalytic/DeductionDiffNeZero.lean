import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ComplexAnalytic.DeductionAnalyticOrderNe

namespace Deduction
namespace Core
namespace CoreArithmeticNs140

open Complex Filter Topology Metric

private theorem diff_ne_zero_of_analytic_order_lem (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ρ : ℂ) (n : ℕ)
    (hn : analyticOrderAt G ρ = n) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, G z = (z - ρ) ^ n * q z) ∧ q ρ ≠ 0 := by
  classical
  obtain ⟨g₀, h_step_hyp_41912, h_step_hyp_53138, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := ((hG.analyticAt ρ).analyticOrderAt_eq_natCast).1 hn
  let q : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else G z / (z - ρ) ^ n
  have h_norm_lt_hyp_88 : q ρ = g₀ ρ := by simp [q]
  have h_ne_zero_hyp_142 : ∀ z, z ≠ ρ → q z = G z / (z - ρ) ^ n := fun z hz => by simp [q, hz]
  have heq : q =ᶠ[𝓝 ρ] g₀ := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with z hz
    by_cases h : z = ρ
    · rw [h]; exact h_norm_lt_hyp_88
    · rw [h_ne_zero_hyp_142 z h, hz, smul_eq_mul]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases h : z = ρ
    · rw [h]
      exact (heq.differentiableAt_iff).2 h_step_hyp_41912.differentiableAt
    · have h_eq_hyp_6872 : q =ᶠ[𝓝 z] fun w => G w / (w - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact h_ne_zero_hyp_142 w hw
      rw [h_eq_hyp_6872.differentiableAt_iff]
      exact (hG z).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = ρ
    · rw [h, h_norm_lt_hyp_88]
      have := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds
      rw [smul_eq_mul] at this
      exact this
    · rw [h_ne_zero_hyp_142 z h]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  · rw [h_norm_lt_hyp_88]; exact h_step_hyp_53138

theorem mvpoly_poly_ne_zero_lem_52 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (Z : Finset ℂ) (IsConvexMeasureExistsPred82 : ∀ ρ ∈ Z, F ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
  classical
  have key : ∀ Z : Finset ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨F, hF, fun s => by simp, fun s hs => ⟨hs, by simp⟩⟩
    | insert σ Z hσ ih =>
      obtain ⟨g, hg, hFg, hg0⟩ := ih
      have h_eq_hyp_4996 : Differentiable ℂ (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) := by
        fun_prop
      have h_step_hyp_23300 : (∏ ρ ∈ Z, (σ - ρ) ^ analyticOrderNatAt F ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hσ (h ▸ hρ)))
      have h_norm_lt_hyp_86 : F = (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g :=
        funext fun s => hFg s
      have h_step_hyp_30152 : analyticOrderAt g σ = (analyticOrderNatAt F σ : ℕ∞) := by
        rw [analytic_order_eq_of_diff_lem F hF s₀ h₀ σ]
        conv_rhs => rw [h_norm_lt_hyp_86]
        rw [analyticOrderAt_mul (h_eq_hyp_4996.analyticAt σ) (hg.analyticAt σ),
          ((h_eq_hyp_4996.analyticAt σ).analyticOrderAt_eq_zero).2 h_step_hyp_23300, zero_add]
      obtain ⟨q, hq, hgq, h_step_hyp_36272⟩ := diff_ne_zero_of_analytic_order_lem g hg σ _ h_step_hyp_30152
      refine ⟨q, hq, fun s => ?_, fun s hs => ?_⟩
      · rw [Finset.prod_insert hσ, hFg s, hgq s]; ring
      · have hgs : g s = 0 := by rw [hgq s, hs, mul_zero]
        obtain ⟨h1, h2⟩ := hg0 s hgs
        refine ⟨h1, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => h_step_hyp_36272 (h ▸ hs), h2⟩
  exact key Z

end CoreArithmeticNs140
end Core
end Deduction
