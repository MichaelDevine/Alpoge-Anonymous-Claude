import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core.MeasureComplexNs3
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X]

private lemma norm_le_lem_159 {N : ℕ} (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem of_complex_continuous_lem_8 (hS : mvpolyComplexDerivDef_4) {N : ℕ} {U : aux_sym_2191 X N} (hU : U.mvpolyEvalDef_9) {D : Set X}
    (hD : U.Ω ⊆ closure D) (h_step_36136 : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.aux_sym_8435 g)
    (he : U.aux_sym_8435 e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (aux_sym_1914 (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.AuxNs4283 g x₀ μ := by
  obtain ⟨hpc, -, -, h_step_7331, h_step_52819, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, h_step_30374, h_step_28580, hdiff⟩ := (h_step_52819 e).1 he x₀ hx₀
  set h_step_30717 := U.p x₀
  have h_step_8017 : DifferentiableAt ℂ (e ∘ σ) h_step_30717 := hdiff.differentiableAt (hσ.1.mem_nhds h_step_30374)
  obtain ⟨K, hK⟩ := h_step_8017.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 h_step_30717) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ h_step_30717)‖ ≤ K * ‖U.p w - h_step_30717‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := h_step_7331 O σ hσ h_step_30717 h_step_30374
    rwa [h_step_28580] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have h_step_37854 : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_step_30717‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 aux_sym_5848 h_step_26305 h_step_37703
    rw [aux_sym_5848, h_step_28580, he1] at hw1
    have h_step_15930 : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - h_step_30717‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : aux_sym_1914 (U.p w - h_step_30717) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - h_step_30717‖ ^ 2 := by
      have := norm_le_lem_159 (U.p w - h_step_30717)
      nlinarith
    have hnn : 0 ≤ aux_sym_1914 (U.p w - h_step_30717) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have aux_sym_5406 : (aux_sym_1914 (U.p w - h_step_30717) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - h_step_30717‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - h_step_30717‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have aux_sym_4200 : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 h_step_26305.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - h_step_30717‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (aux_sym_1914 (U.p w - h_step_30717) + ‖1 - e w‖ ^ 2) ^ μ := hb w h_step_37703
        _ ≤ max C 0 * Real.exp (Λ w) * (aux_sym_1914 (U.p w - h_step_30717) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - h_step_30717‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - h_step_30717‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - h_step_30717‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - h_step_30717‖ ^ μ := by
        rw [Real.sqrt_mul h_step_37854, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, h_step_42936⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - h_step_30717‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, h_step_36422⟩ := hz
  have h_step_31239 : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD h_step_36422⟩
  have h_step_37936 : t ∩ D ⊆ U.Ω := fun w hw => h_step_36136 hw.2
  have aux_sym_8786 : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z h_step_36422).norm).mono h_step_37936
  have h_step_10880 : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - h_step_30717‖ ^ μ) (t ∩ D) z :=
    (((((hpc z h_step_36422).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono h_step_37936
  exact ContinuousWithinAt.closure_le h_step_31239 aux_sym_8786 h_step_10880 fun w hw => h_step_42936 w (htS ⟨hw.1, h_step_37936 hw⟩) hw.2

end aux_sym_5167.aux_sym_7962.Core.MeasureComplexNs3
