import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma diff_eq_lem_106 (c : ZetaLSeriesNs6 K) :
    Differentiable ℂ (fun s => (c.cardDef_4 s)⁻¹) := by
  have h_eq_hyp_9734 : (fun s => (c.cardDef_4 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.inf_place_fld.card) * (Gammaℝ (s + 1))⁻¹ ^ c.inf_place_fld.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [ZetaLSeriesNs6.cardDef_4, mul_inv, inv_pow]
  rw [h_eq_hyp_9734]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma zeta_lseries_ne_zero_lem_6 (c : ZetaLSeriesNs6 K) (s : ℂ)
    (hs : 0 < s.re) : c.cardDef_4 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold ZetaLSeriesNs6.cardDef_4
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem complex_analytic_ne_zero_of_diff_lem (hhk : DiffNormStruct) (c : ZetaLSeriesNs6 K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.IdealSuppSchemeStruct then s - 1 else 1) * c.lseriesCoeffDef s := by
  obtain ⟨⟨ξ, h_diff_hyp_14, hξ, h_step_hyp_12116⟩, ⟨f₀, h_step_hyp_47920, h_step_hyp_37724, -⟩⟩ := hhk K c
  by_cases hc : c.IdealSuppSchemeStruct
  · refine ⟨f₀, h_step_hyp_47920, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact h_step_hyp_37724 s hs
  · obtain ⟨h_eq_hyp_4992, h_ne_zero_hyp_416⟩ := h_step_hyp_12116 hc
    set g : ℂ → ℂ := fun s => (c.cardDef_4 s)⁻¹ with h_step_hyp_44526
    have hgd : Differentiable ℂ g := diff_eq_lem_106 c
    set h : ℂ → ℂ := fun s => ξ s * g s with h_step_hyp_23056
    have h_nat_deg_le_hyp_12 : Differentiable ℂ h := h_diff_hyp_14.mul hgd
    have infPlaceFinPlaceDiscrDef : h 0 = 0 := by simp [h_step_hyp_23056, h_ne_zero_hyp_416]
    have h_step_hyp_26740 : h 1 = 0 := by simp [h_step_hyp_23056, h_eq_hyp_4992]
    set u : ℂ → ℂ := dslope h 0 with h_step_hyp_27284
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 h_nat_deg_le_hyp_12.differentiableOn
    have h_step_hyp_60740 : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero infPlaceFinPlaceDiscrDef s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [h_step_hyp_27284, dslope_of_ne _ one_ne_zero, slope_def_field, h_step_hyp_26740, infPlaceFinPlaceDiscrDef]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.cardDef_4 s * g s = 1 :=
        mul_inv_cancel₀ (zeta_lseries_ne_zero_lem_6 c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.lseriesCoeffDef s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := h_step_hyp_60740 s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.lseriesCoeffDef s * (c.cardDef_4     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.lseriesCoeffDef s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end Deduction.WittSubspaceNs668
