import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma diff_eq_lem_106 {K : Type} [Field K] [NumberField K]
    (c : ZetaLSeriesNs6 K) : Differentiable ℂ (fun s => (c.cardDef_4 s)⁻¹) := by
  have h_eq_hyp_9734 : (fun s => (c.cardDef_4 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.inf_place_fld.card) * (Gammaℝ (s + 1))⁻¹ ^ c.inf_place_fld.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [ZetaLSeriesNs6.cardDef_4, mul_inv, inv_pow]
  rw [h_eq_hyp_9734]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma zeta_lseries_ne_zero_lem_6 {K : Type} [Field K] [NumberField K] (c : ZetaLSeriesNs6 K)
    (s : ℂ) (hs : 0 < s.re) : c.cardDef_4 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold ZetaLSeriesNs6.cardDef_4
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem norm_le_lem_1040 (hH : DiffNormStruct) {K : Type} [Field K]
    [NumberField K] (c : ZetaLSeriesNs6 K) (hc : ¬ c.IdealSuppSchemeStruct) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.lseriesCoeffDef s‖ ≤ B := by
  obtain ⟨⟨ξ, h_diff_hyp_14, hξ, h_step_hyp_12116⟩, -⟩ := hH K c
  obtain ⟨h_eq_hyp_4992, -⟩ := h_step_hyp_12116 hc
  set g : ℂ → ℂ := fun s => (c.cardDef_4 s)⁻¹ with h_step_hyp_44526
  have hgd : Differentiable ℂ g := diff_eq_lem_106 c
  set h : ℂ → ℂ := fun s => ξ s * g s with h_step_hyp_23056
  have h_nat_deg_le_hyp_12 : Differentiable ℂ h := h_diff_hyp_14.mul hgd
  have h_step_hyp_26740 : h 1 = 0 := by simp [h_step_hyp_23056, h_eq_hyp_4992]
  set u : ℂ → ℂ := dslope h 1 with h_step_hyp_27284
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_nat_deg_le_hyp_12.differentiableOn
  have h_step_hyp_60740 : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero h_step_hyp_26740 s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.lseriesCoeffDef s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.cardDef_4 s * g s = 1 :=
      mul_inv_cancel₀ (zeta_lseries_ne_zero_lem_6 c s (by linarith))
    have key : (s - 1) * (s * c.lseriesCoeffDef s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.lseriesCoeffDef s)
          = s * (s - 1) * c.lseriesCoeffDef s * (c.cardDef_4 s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (h_step_hyp_60740 s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 det_eq_lem_132 => ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, det_eq_lem_132⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s core_arithmetic_eq_of_has_deriv_lem_2
  have hnorm : ‖(s : ℂ)‖ * ‖c.lseriesCoeffDef s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have h_norm_hyp_78 : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [h_norm_hyp_78] at hnorm
  have h0 : 0 ≤ ‖c.lseriesCoeffDef s‖ := norm_nonneg _
  nlinarith

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
