module

public import Proofs.ConvexMeasure.AnalyticZeroFreeTendstoContAbs
public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegrableMeasurableNorm
public import Proofs.ZetaLSeries.AnalyticZeroFreeIntegralEqRiemann

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem convex_measure_prop_of_riemann_zeta_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (IsRiemannZetaAnalyticAbsNeZeroPred h R) s :=
  zeta_lseries_prop_of_riemann_zeta_analytic_lem_6 hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem convex_measure_eq_of_riemann_zeta_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re : ℂ) = IsRiemannZetaAnalyticAbsNeZeroPred h R 0 :=
  Complex.ext (by simp) (by simp [zeta_lseries_eq_zero_of_riemann_zeta_analytic_lem hh hR hR' hsum])

theorem integral_eq_of_riemann_zeta_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L integralDef_6 (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (IsRiemannZetaAnalyticAbsNeZeroPred h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((integralDef_6 t - (IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrable_eq_lem_106 hL hs
  have norm_le_lem_352 : IntegrableOn (fun t : ℝ => (((IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have h_eq_hyp_9734 : (fun t : ℝ => ((integralDef_6 t - (IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (integralDef_6 t : ℂ) * Complex.exp (-s * t) -
      (((IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [h_eq_hyp_9734, integral_sub hi1 norm_le_lem_352, integral_const_mul, integral_eq_of_riemann_zeta_deriv_lem hsum hs,
    integral_eq_lem_432 hs, convex_measure_eq_of_riemann_zeta_analytic_lem hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem tendsto_prop_of_riemann_zeta_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto integralDef_6 atTop (𝓝 (IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re) := by
  obtain ⟨L, hL⟩ := convex_measure_prop_lem_1462
  have hG : LipschitzOnWith L (fun t => integralDef_6 t - (IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (IsRiemannZetaAnalyticAbsNeZeroPred h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (zeta_lseries_prop_lem (convex_measure_prop_of_riemann_zeta_analytic_lem hh hR hR' (by simp))
      (convex_measure_prop_of_riemann_zeta_analytic_lem hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := tendsto_prop_of_cont_abs_lem hG hF
    (fun s hs => integral_eq_of_riemann_zeta_analytic_lem hh hR hR' hsum hL hs)
  simpa using ht.add_const (IsRiemannZetaAnalyticAbsNeZeroPred h R 0).re

end AnalyticZeroFree
