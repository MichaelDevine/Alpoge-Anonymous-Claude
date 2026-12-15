module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1462
public import Proofs.ZetaLSeries.AnalyticZeroFreeLogPrime

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

open Set

noncomputable def riemannZetaDerivDef (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def IsRiemannZetaAnalyticAbsNeZeroPred (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (riemannZetaDerivDef h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem zeta_lseries_prop_of_riemann_zeta_analytic_lem (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (core_arithmetic_eq_of_has_deriv_lem_2 : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (riemannZetaDerivDef h R) w := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] riemannZetaDerivDef h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z matrix_linear_eq_lem_13028
    have h_step_hyp_3250 : z ≠ 1 := matrix_linear_eq_lem_13028
    simp only [riemannZetaDerivDef, h_step_hyp_3250, ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ matrix_linear_eq_of_mvpoly_poly_lem_12
  have h1 := riemann_zeta_deriv_eq_lem hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w core_arithmetic_eq_of_has_deriv_lem_2)

theorem zeta_lseries_prop_of_riemann_zeta_analytic_lem_2 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (riemannZetaDerivDef h R) 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] riemannZetaDerivDef h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have h_step_hyp_7718 : w ≠ 1 := hw1
      simp only [riemannZetaDerivDef, h_step_hyp_7718, ↓reduceIte]
      rw [hw]
      ring
    · simp [riemannZetaDerivDef]
  exact (hR.sub (hh 1 (by norm_num))).congr matrix_linear_eq_of_mvpoly_poly_lem_12

theorem zeta_lseries_prop_of_riemann_zeta_analytic_lem_4 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (riemannZetaDerivDef h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact zeta_lseries_prop_of_riemann_zeta_analytic_lem_2 hh hR hR'
  · exact zeta_lseries_prop_of_riemann_zeta_analytic_lem hh hw1 core_arithmetic_eq_of_has_deriv_lem_2 hz

theorem log_prime_eq_of_riemann_zeta_deriv_lem
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + riemannZetaDerivDef h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [riemannZetaDerivDef, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem zeta_lseries_prop_of_riemann_zeta_analytic_lem_6 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (IsRiemannZetaAnalyticAbsNeZeroPred h R) s := by
  have h_cont_hyp_12 : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => riemannZetaDerivDef h R (z + 1)) s :=
    AnalyticAt.comp (g := riemannZetaDerivDef h R) (f := fun z : ℂ => z + 1) (x := s)
      (zeta_lseries_prop_of_riemann_zeta_analytic_lem_4 hh hR hR' h_cont_hyp_12 hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end AnalyticZeroFree
