module

public import Proofs.Measure.MeasureIntegralComplex27
public import Proofs.Measure.MeasurableMeasureIntegrable71
public import Proofs.Measure.MeasureIntegralComplex19

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem complex_analytic_of_deriv_lem_8 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (complexDef_133 h R) s :=
  complex_analytic_of_deriv_lem_11 hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem complex_eq_of_analytic_deriv_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((complexDef_133 h R 0).re : ℂ) = complexDef_133 h R 0 :=
  Complex.ext (by simp) (by simp [eq_zero_of_complex_analytic_lem_2 hh hR hR' hsum])

theorem integral_complex_eq_of_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L integralExpDef_2 (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (complexDef_133 h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((integralExpDef_2 t - (complexDef_133 h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrable_complex_of_nnreal_lem_3 hL hs
  have aux_sym_3241 : IntegrableOn (fun t : ℝ => (((complexDef_133 h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have h_step_55675 : (fun t : ℝ => ((integralExpDef_2 t - (complexDef_133 h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (integralExpDef_2 t : ℂ) * Complex.exp (-s * t) -
      (((complexDef_133 h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [h_step_55675, integral_sub hi1 aux_sym_3241, integral_const_mul, integral_complex_of_deriv_lem hsum hs,
    integral_complex_eq_lem_17 hs, complex_eq_of_analytic_deriv_lem hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem tendsto_nhds_of_complex_lem_21 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto integralExpDef_2 atTop (𝓝 (complexDef_133 h R 0).re) := by
  obtain ⟨L, hL⟩ := nnreal_exists_lem_8
  have hG : LipschitzOnWith L (fun t => integralExpDef_2 t - (complexDef_133 h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (complexDef_133 h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (complex_analytic_lem_28 (complex_analytic_of_deriv_lem_8 hh hR hR' (by simp))
      (complex_analytic_of_deriv_lem_8 hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := tendsto_nhds_of_integral_lem_2 hG hF
    (fun s hs => integral_complex_eq_of_analytic_lem hh hR hR' hsum hL hs)
  simpa using ht.add_const (complexDef_133 h R 0).re

end aux_sym_9833
