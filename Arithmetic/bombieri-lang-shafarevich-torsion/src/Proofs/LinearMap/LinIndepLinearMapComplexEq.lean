import Proofs.General.AuxLemmas407

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

private lemma complex_eq_of_lin_indep_lem {N k : ℕ} (B : Fin k → AuxStruct22 N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : AuxStruct22 N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma eq_of_complex_norm_lem_18 {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : AuxStruct22 n →L[ℂ] M} (h : ∀ j, f (aux_decl_1015 j) = g (aux_decl_1015 j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [aux_decl_1015] using h j

private lemma of_complex_dist_lem_10 {N : ℕ} (ℓ : AuxStruct22 N →L[ℂ] ℂ) (k : AuxStruct22 N → ℝ)
    (y₀ : AuxStruct22 N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (aux_sym_6647 : ∀ z, r < dist z y₀ → k z = 0) :
    auxDef_262 fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have h_step_16070 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, h_step_16070]
      filter_upwards [h1, h2] with z aux_sym_10234 hz2
      apply aux_sym_6647
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have h_step_34892 : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem AuxNs4629 : AuxNs289 := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := complex_eq_of_lin_indep_lem _ hB
  set h_step_56093 := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : AuxStruct22 N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : AuxStruct22 N →L[ℂ] AuxStruct22 n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have h_step_12694 : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [complexDerivDef_41] at this
    simp [ℓ, y₀, this]
  have h_step_49903 : L y₀ = 0 := by
    have := hΛ 0
    simp [complexDerivDef_41] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have h_step_37775 : ℓ.comp h_step_56093 = 0 := by
    refine eq_of_complex_norm_lem_18 fun j => ?_
    have := hΛ j.succ
    simp [complexDerivDef_41] at this
    simp [ℓ, h_step_56093, this, (Fin.succ_ne_zero j).symm]
  have h_step_6363 : L.comp h_step_56093 = ContinuousLinearMap.id ℂ _ := by
    refine eq_of_complex_norm_lem_18 fun j => ?_
    have := hΛ j.succ
    simp [complexDerivDef_41, aux_decl_1015] at this
    ext i
    simp [L, h_step_56093, aux_decl_1015, this, Pi.single_apply]
  have h_step_21211 : HasFDerivAt χ h_step_56093 t₀ := hχ.differentiableAt.hasFDerivAt
  set G : AuxStruct22 n → AuxStruct22 n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have h_step_32086 : ContDiffAt ℂ ω G t₀ := by
    have h_step_16723 : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ h_step_16723).inv (by simpa [y₀] using h_step_12694.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ h_step_16723)
  have h_step_43943 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (AuxStruct22 n) : AuxStruct22 n →L[ℂ] AuxStruct22 n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp h_step_56093) t₀ := ℓ.hasFDerivAt.comp t₀ h_step_21211
    have h_step_48525 := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, h_step_12694])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp h_step_56093) t₀ := L.hasFDerivAt.comp t₀ h_step_21211
    refine (h_step_48525.smul h2).congr_fderiv ?_
    rw [h_step_37775, h_step_6363]
    simp [← hy₀, h_step_12694, h_step_49903]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := h_step_32086.localInverse h_step_43943 hn
  have h_step_3871 : ContDiffAt ℂ ω H (G t₀) := h_step_32086.to_localInverse h_step_43943 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (h_step_32086.hasStrictFDerivAt' h_step_43943 hn).eventually_left_inverse
  have h_step_43199 : G t₀ = L y₀ := by simp [G, ← hy₀, h_step_12694]
  have h_step_2679 : H (G t₀) = t₀ := hleft.self_of_nhds
  have aux_sym_4595 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have h_step_44441 : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [h_step_43199]; exact L.continuous.tendsto y₀
    have h_step_42719 : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [h_step_2679] using h_step_3871.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := h_step_44441.eventually (h_step_3871.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := h_step_44441.eventually (h_step_42719.eventually hψ)
    filter_upwards [e1, e2] with z aux_sym_10234 hz2
    exact hz2.comp z (((aux_sym_10234.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp aux_sym_4595
  have h_step_7827 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at h_step_12694
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have h_step_4685 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have h_step_2562 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : AuxStruct22 N → ℝ := fun z => β z * ψ (H (L z))
  have aux_sym_6647 : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact aux_sym_6647 w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), of_complex_dist_lem_10 ℓ k y₀ ρ hk (by linarith) aux_sym_6647, ?_⟩
  have h_step_16723 := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp h_step_16723).inv₀ (by simp [← hy₀, h_step_12694])).smul h_step_16723
  have aux_sym_2202 : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, h_step_12694] using hpc.tendsto
  have aux_sym_7472 : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    aux_sym_2202.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [aux_sym_7472, hleft] with t aux_sym_799 aux_sym_4050
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall aux_sym_799, hL, aux_sym_4050, one_mul]

end aux_sym_5167.AuxNs5459
