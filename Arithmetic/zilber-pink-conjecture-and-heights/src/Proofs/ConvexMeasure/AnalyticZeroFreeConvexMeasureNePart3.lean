module

public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegralLt

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem convex_measure_ne_zero_lem_144 {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem convex_measure_ne_zero_lem_218 {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem convex_measure_eq_lem_3056 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := convex_measure_ne_zero_lem_144 hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem convex_measure_eq_lem_1412 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := convex_measure_ne_zero_lem_144 hs
  exact ((convex_measure_eq_lem_1826 h1).sub (convex_measure_eq_lem_1826 h2)).add
    (convex_measure_eq_lem_1826 h3)

theorem convex_measure_eq_lem_5810 {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := convex_measure_ne_zero_lem_144 hs
  exact ((convex_measure_eq_lem_1826 h1).sub (convex_measure_eq_lem_1826 h2)).add
    (convex_measure_eq_lem_1826 h3)

theorem analytic_prop_of_riemann_zeta_lem
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 2) (abs_eq_lem_1206 : ZetaLSeriesNs38 δ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {s : ℂ | -δ < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → IsRiemannZetaAnalyticAbsNeZeroPred h R s = B s := by
  obtain ⟨L, hL⟩ := convex_measure_prop_lem_1462
  have h_step_hyp_61688 := convex_measure_eq_of_riemann_zeta_analytic_lem hh hR hR' hsum
  have hlim := tendsto_prop_of_riemann_zeta_analytic_lem hh hR hR' hsum
  have h_ne_zero_hyp_1368 : AnalyticAt ℂ (IsRiemannZetaAnalyticAbsNeZeroPred h R) 0 :=
    convex_measure_prop_of_riemann_zeta_analytic_lem hh hR hR' (by simp)
  set A := IsRiemannZetaAnalyticAbsNeZeroPred h R with hA
  set c := (A 0).re with hc
  obtain ⟨matrixLinearDef_298, h_finrank_le_hyp_28⟩ := convex_measure_prop_lem_1766 (a := ![12, -24, 12]) integral_lt_lem hL
  have h_step_hyp_43654 : LipschitzOnWith matrixLinearDef_298 convexMeasureDef_586 (Ici 0) := h_finrank_le_hyp_28
  have h_step_hyp_55698 : Tendsto convexMeasureDef_586 atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_sum_prop_lem_2 (a := ![12, -24, 12]) integral_lt_lem hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := log_eventually_lem_14 (by linarith) abs_eq_lem_1206
  obtain ⟨C', hC'⟩ := convex_measure_eventually_of_tendsto_lem hδ (Real.log_pos one_lt_two) h_step_hyp_55698 hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => convexMeasureDef_586 t - 4 * c + C' * rexp (-δ * t) with hf
  set contDerivSumDef : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-s * t)
    with h_eq_hyp_6942
  set P : ℂ → ℂ := fun s => 12 * contDerivSumDef 1 / (1 - s) - 24 * contDerivSumDef 2 / (2 - s) + 12 * contDerivSumDef 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have h_eq_hyp_9734 : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((convexMeasureDef_586 t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have h_exp_eq_hyp_10 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (convexMeasureDef_586 t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrable_eq_lem_106 h_step_hyp_43654 hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrable_eq_lem_122 hsδ).const_mul _⟩
  have h_step_hyp_14538 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, norm_le_lem_352, h_step_hyp_55344⟩ := h_exp_eq_hyp_10 s hs
    rw [h_eq_hyp_9734]
    exact (hi1.sub norm_le_lem_352).add h_step_hyp_55344
  have h_step_hyp_61522 : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, norm_le_lem_352, h_step_hyp_55344⟩ := h_exp_eq_hyp_10 s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have h_le_hyp_15072 : s + δ ≠ 0 := convex_measure_ne_zero_lem_218 (by linarith)
    obtain ⟨h1, h2, h3⟩ := convex_measure_ne_zero_lem_144 hs1
    have hi12 : IntegrableOn (fun t : ℝ => (convexMeasureDef_586 t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub norm_le_lem_352
    rw [h_eq_hyp_9734, integral_add hi12 h_step_hyp_55344, integral_sub hi1 norm_le_lem_352, integral_const_mul,
      integral_const_mul, integral_eq_lem_248 hL hs hs1, integral_eq_lem_432 hs,
      integral_eq_lem_72 hsδ, integral_eq_of_riemann_zeta_deriv_lem (R := R) hsum hs]
    simp only [hF, hP, hq, h_eq_hyp_6942]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← h_step_hyp_61688]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have h_integrable_hyp_70 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (h_step_hyp_14538 σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have h_mem_hyp_488 : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have core_arithmetic_eq_of_has_deriv_lem_2 : (σ : ℂ).re < 1 := by simpa using hσ1
    have h_eq_hyp_1136 : AnalyticAt ℂ A σ := zeta_lseries_prop_of_riemann_zeta_analytic_lem_6 hh hR hR'
      (by simpa using hσ2) (riemann_zeta_ne_zero_lem_8 hσ2)
    have coeff_ne_zero_of_val_lem : (σ : ℂ) + δ ≠ 0 := convex_measure_ne_zero_lem_218 (by simpa using hσ)
    rw [hF]
    exact ((((convex_measure_eq_lem_1412 core_arithmetic_eq_of_has_deriv_lem_2).mul (zeta_lseries_prop_lem h_ne_zero_hyp_1368 h_eq_hyp_1136)).add
      (analyticAt_const.mul (convex_measure_eq_lem_3056 core_arithmetic_eq_of_has_deriv_lem_2))).sub
      (convex_measure_eq_lem_5810 core_arithmetic_eq_of_has_deriv_lem_2)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) coeff_ne_zero_of_val_lem)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have h_mem_hyp_2302 := integrable_lt_of_integral_lem (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos h_integrable_hyp_70 h_mem_hyp_488
    (fun σ hσ hσ1 => (h_step_hyp_61522 σ (by simpa using hσ) (by simpa using hσ1)).symm)
  have hE := analytic_abs_lt_of_integrable_lem (f := fun t => (f t : ℂ)) (σ₀ := -δ) (fun σ hσ =>
    IntegrableOn.congr_fun (Integrable.ofReal (h_mem_hyp_2302 σ hσ)) (fun t _ => (hcast σ t).symm)
      measurableSet_Ioi)
  refine ⟨fun s => (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
    ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ)),
    fun s hs => ?_, fun s hs hs1 => ?_⟩
  · have hs1 : s.re < 1 := hs.2
    have coeff_ne_zero_of_val_lem : s + δ ≠ 0 := convex_measure_ne_zero_lem_218 hs.1
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : AnalyticAt ℂ (fun z : ℂ => z * ((1 - z) * (2 - z) * (3 - z) / 24)) s := by
      fun_prop
    have hq' : AnalyticAt ℂ q s := by
      rw [hq]
      exact convex_measure_eq_lem_3056 hs1
    have hP' : AnalyticAt ℂ P s := by
      rw [hP]
      exact convex_measure_eq_lem_5810 hs1
    exact analyticAt_const.add (matrix_linear_eq_of_mvpoly_poly_lem_444.mul ((((hE s hs.1).sub (analyticAt_const.mul hq')).add
      hP').sub (analyticAt_const.div (analyticAt_id.add analyticAt_const) coeff_ne_zero_of_val_lem)))
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨h1, h2, h3⟩ := convex_measure_ne_zero_lem_144 hs1
    have h_le_hyp_15072 : s + δ ≠ 0 := convex_measure_ne_zero_lem_218 (by linarith)
    show A s = (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
      ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ))
    rw [h_step_hyp_61522 s hs hs1, hF]
    simp only
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← h_step_hyp_61688]
    field_simp
    ring

end AnalyticZeroFree
