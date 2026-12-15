module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Proofs.ConvexMeasure.AnalyticZeroFreeTendstoContAbs
public import Proofs.ConvexMeasure.AnalyticZeroFreeAnalyticAbsLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEventually
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1462
public import Proofs.ZetaLSeries.AnalyticZeroFreeLogPrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure550
public import Proofs.ZetaLSeries.AnalyticZeroFreeRiemannZetaNe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEventuallyPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeRiemannZetaNe

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

theorem ZetaLSeriesNs32.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : ZetaLSeriesNs32 δ) : ZetaLSeriesNs32 δ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x ⟨x', hx', hint⟩ hx1
  refine ⟨x', hx', hint.trans ?_⟩
  have h1 : x ^ (-δ) ≤ x ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg (by linarith) _
  calc C * x ^ (-δ) ≤ max C 0 * x ^ (-δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    _ ≤ max C 0 * x ^ (-δ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

theorem zeta_lseries_prop_of_riemann_zeta_lem
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  have right : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [not_le] at h1
      have prop_fld_1244 : 0 < (3 / 2 - s.re) / 2 := by linarith
      have hδ1 : (3 / 2 - s.re) / 2 < 1 / 2 := by linarith
      exact h _ prop_fld_1244 hδ1 s (by linarith)
  intro s hs matrixLinearDef_1304 _
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have core_arithmetic_eq_of_has_deriv_lem_2 : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hn : ∀ n : ℕ, (1 - s) ≠ -n := by
      intro n hn
      have h2 : s = 1 + n := by linear_combination -hn
      have h3 : s.re = 1 + n := by rw [h2]; simp
      have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hs0 : (1 - s) ≠ 1 := by
      intro h0
      have h2 : s = 0 := by linear_combination -h0
      rw [h2, riemannZeta_zero] at hs
      norm_num at hs
    have hfe := riemannZeta_one_sub hn hs0
    rw [sub_sub_cancel, hs] at hfe
    have hζ := right _ core_arithmetic_eq_of_has_deriv_lem_2
    have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have deriv_coeff_nat_deg_le_lem_6 : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 => by
        have := h0.1
        norm_num [Real.pi_ne_zero] at this
    have hcos : Complex.cos (π * (1 - s) / 2) ≠ 0 := by
      rw [Ne, Complex.cos_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : s = -2 * k := by
        have : (π : ℂ) * (1 - s) = π * (2 * k + 1) := by linear_combination 2 * hk
        have := mul_left_cancel₀ hπ this
        linear_combination -this
      have h3 : s.re = -2 * k := by rw [h2]; simp
      have core_arithmetic_exists_lem_758 : 0 ≤ k := by
        by_contra hneg
        rw [not_le] at hneg
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        linarith
      rcases core_arithmetic_exists_lem_758.eq_or_lt with schemes_curves_mem_lem_272 | schemes_curves_mem_lem_272
      · have h4 : s = 0 := by rw [h2, ← schemes_curves_mem_lem_272]; simp
        rw [h4, riemannZeta_zero] at hs
        norm_num at hs
      · apply matrixLinearDef_1304
        refine ⟨(k - 1).toNat, ?_⟩
        rw [h2]
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have h5 : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
        rw [h5]
        ring
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    exact absurd hfe.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 deriv_coeff_nat_deg_le_lem_6) hΓ) hcos) hζ)
  · exact heq
  · exact absurd hs (right s hgt)

theorem ZetaLSeriesNs38.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : ZetaLSeriesNs38 δ) : ZetaLSeriesNs38 δ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x ⟨x', hx', hS⟩ hx1
  refine ⟨x', hx', fun S hSp => (hS S hSp).trans ?_⟩
  have h1 : x ^ (-δ) ≤ x ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg (by linarith) _
  have h3 : C * x ^ (-δ) ≤ max C 0 * x ^ (-δ') :=
    calc C * x ^ (-δ) ≤ max C 0 * x ^ (-δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ max C 0 * x ^ (-δ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  linarith

theorem zeta_lseries_prop_lem_10 (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ZetaLSeriesNs38 δ) :
    RiemannHypothesis :=
  zeta_lseries_prop_of_riemann_zeta_lem fun δ hδ prop_fld_1140 =>
    riemann_zeta_ne_zero_lem hδ prop_fld_1140.le (h δ hδ prop_fld_1140)

end AnalyticZeroFree
