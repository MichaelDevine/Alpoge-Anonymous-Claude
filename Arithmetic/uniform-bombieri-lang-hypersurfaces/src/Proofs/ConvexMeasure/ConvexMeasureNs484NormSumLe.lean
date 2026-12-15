import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core.ConvexMeasureNs484
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X]

private lemma norm_sum_le_lem_82 {N : ℕ} (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem convex_measure_prop_of_cont_exp_lem (hS : IsMvpolyPolyDerivNeZeroPred) {N : ℕ} {U : MatrixLinearNs626 X N} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {D : Set X}
    (hD : U.Ω ⊆ closure D) (h_step_hyp_40914 : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.ComplexAnalyticNs154 g)
    (he : U.ComplexAnalyticNs154 e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (matrixNormSumDef (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.VanishesAt g x₀ μ := by
  obtain ⟨hpc, -, -, h_le_hyp_1992, h_step_hyp_59684, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, h_eq_hyp_5250, h_step_hyp_32424, hdiff⟩ := (h_step_hyp_59684 e).1 he x₀ hx₀
  set h_poly_hyp_58 := U.p x₀
  have h_sum_le_hyp_20 : DifferentiableAt ℂ (e ∘ σ) h_poly_hyp_58 := hdiff.differentiableAt (hσ.1.mem_nhds h_eq_hyp_5250)
  obtain ⟨K, hK⟩ := h_sum_le_hyp_20.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 h_poly_hyp_58) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ h_poly_hyp_58)‖ ≤ K * ‖U.p w - h_poly_hyp_58‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := h_le_hyp_1992 O σ hσ h_poly_hyp_58 h_eq_hyp_5250
    rwa [h_step_hyp_32424] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_poly_hyp_58‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 core_arithmetic_exists_lem_718 h_le_hyp_7358 h_mem_hyp_2902
    rw [core_arithmetic_exists_lem_718, h_step_hyp_32424, he1] at hw1
    have h_step_hyp_18030 : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - h_poly_hyp_58‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : matrixNormSumDef (U.p w - h_poly_hyp_58) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - h_poly_hyp_58‖ ^ 2 := by
      have := norm_sum_le_lem_82 (U.p w - h_poly_hyp_58)
      nlinarith
    have hnn : 0 ≤ matrixNormSumDef (U.p w - h_poly_hyp_58) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have deriv_coeff_nat_deg_le_lem_6 : (matrixNormSumDef (U.p w - h_poly_hyp_58) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - h_poly_hyp_58‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - h_poly_hyp_58‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have matrix_linear_eq_lem_5150 : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 h_le_hyp_7358.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - h_poly_hyp_58‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (matrixNormSumDef (U.p w - h_poly_hyp_58) + ‖1 - e w‖ ^ 2) ^ μ := hb w h_mem_hyp_2902
        _ ≤ max C 0 * Real.exp (Λ w) * (matrixNormSumDef (U.p w - h_poly_hyp_58) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - h_poly_hyp_58‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - h_poly_hyp_58‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - h_poly_hyp_58‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - h_poly_hyp_58‖ ^ μ := by
        rw [Real.sqrt_mul h_ne_zero_hyp_1368, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, h_mem_hyp_3302⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_poly_hyp_58‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, h_mem_hyp_2812⟩ := hz
  have h_mem_hyp_2416 : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD h_mem_hyp_2812⟩
  have h_subset_hyp_178 : t ∩ D ⊆ U.Ω := fun w hw => h_step_hyp_40914 hw.2
  have matrix_linear_mem_lem_2216 : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z h_mem_hyp_2812).norm).mono h_subset_hyp_178
  have h_cont_hyp_62 : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - h_poly_hyp_58‖ ^ μ) (t ∩ D) z :=
    (((((hpc z h_mem_hyp_2812).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono h_subset_hyp_178
  exact ContinuousWithinAt.closure_le h_mem_hyp_2416 matrix_linear_mem_lem_2216 h_cont_hyp_62 fun w hw => h_mem_hyp_3302 w (htS ⟨hw.1, h_subset_hyp_178 hw⟩) hw.2

end Arithmetic2.MilnorWood.Core.ConvexMeasureNs484
