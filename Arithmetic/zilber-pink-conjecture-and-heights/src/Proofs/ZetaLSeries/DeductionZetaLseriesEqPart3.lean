import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

theorem zeta_lseries_eq_lem_46 (hL : Statement2) (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K]
    {s : ℂ} (h : mvpolyPolyMatrixDef_100 hFE K s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, h_diff_on_diff_hyp_30, h_step_hyp_1654, h_mem_hyp_3606⟩ := hL K
  have ha : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    exact_mod_cast abs_ne_zero.mpr this
  have deriv_coeff_nat_deg_le_lem_6 : ∀ t : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2) ≠ 0 := fun t => by
    rw [cpow_def_of_ne_zero ha]; exact exp_ne_zero _
  have hd : Differentiable ℂ (fun t : ℂ => mvpolyPolyMatrixDef_100 hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) := by
    have h1 : Differentiable ℂ (fun t : ℂ => (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹) :=
      ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl ha)).inv deriv_coeff_nat_deg_le_lem_6
    exact (((diff_eq_lem_56 hFE K).mul h1).mul (differentiable_Gammaℝ_inv.pow _)).mul
      (differentiable_Gammaℂ_inv.pow _)
  have hg : Differentiable ℂ (fun t : ℂ => t * Z t) := differentiable_id.mul h_diff_on_diff_hyp_30
  have heq : (fun t : ℂ => mvpolyPolyMatrixDef_100 hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) =
      fun t : ℂ => t * Z t := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
      (fun z _ => hg.analyticAt z) (z₀ := 2)
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with t ht
    have ht' : 1 < t.re := ht
    have hR : Gammaℝ t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hC : Gammaℂ t ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by linarith))
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact exp_ne_zero _
    have hA := deriv_coeff_nat_deg_le_lem_6 t
    rw [dedekind_zeta_discr_abs_eq_lem hFE K ht', h_step_hyp_1654 t ht', inv_pow, inv_pow]
    field_simp
  have key : ∀ t : ℂ, 0 < t.re → mvpolyPolyMatrixDef_100 hFE K t = 0 → t.re = 1 / 2 := by
    intro t ht h0
    have h2 : t * Z t = 0 := by
      have h3 := congrFun heq t
      rw [← h3, h0]
      simp
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      simp at ht
    exact h_mem_hyp_3606 t ht ((mul_eq_zero.mp h2).resolve_left matrix_linear_exists_lem_1318)
  rcases lt_or_ge 0 s.re with hs | hs
  · exact key s hs h
  · have h4 := key (1 - s) (by rw [sub_re, one_re]; linarith) (by rw [dedekind_zeta_discr_abs_lt_lem]; exact h)
    rw [sub_re, one_re] at h4
    linarith

end ZetaLSeriesNs2

end Deduction
