module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Proofs.Measure.MeasureIntegralComplex27
public import Proofs.Measure.MeasureIntegrableIntegralLt6
public import Proofs.Measure.MeasureTendstoEventuallyLe8
public import Proofs.Measure.MeasureIntegralComplexExists3
public import Proofs.Measure.MeasurePrimeComplex
public import Proofs.Measure.MeasurableMeasureIntegrable103
public import Proofs.Measure.MeasureComplexFilterNeZero
public import Proofs.Measure.MeasureComplexAnalyticEqZero2
public import Proofs.Convex.ConvexMeasureComplexNeZero

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem AuxNs3799.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : AuxNs3799 δ) : AuxNs3799 δ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x ⟨x', hx', hint⟩ hx1
  refine ⟨x', hx', hint.trans ?_⟩
  have h1 : x ^ (-δ) ≤ x ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg (by linarith) _
  calc C * x ^ (-δ) ≤ max C 0 * x ^ (-δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    _ ≤ max C 0 * x ^ (-δ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

theorem of_complex_lem_239
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  have right : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [not_le] at h1
      have aux_sym_6035 : 0 < (3 / 2 - s.re) / 2 := by linarith
      have hδ1 : (3 / 2 - s.re) / 2 < 1 / 2 := by linarith
      exact h _ aux_sym_6035 hδ1 s (by linarith)
  intro s hs aux_sym_8846 _
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have aux_sym_8919 : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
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
    have hζ := right _ aux_sym_8919
    have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have aux_sym_5406 : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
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
      have aux_sym_6142 : 0 ≤ k := by
        by_contra hneg
        rw [not_le] at hneg
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        linarith
      rcases aux_sym_6142.eq_or_lt with aux_sym_6640 | aux_sym_6640
      · have h4 : s = 0 := by rw [h2, ← aux_sym_6640]; simp
        rw [h4, riemannZeta_zero] at hs
        norm_num at hs
      · apply aux_sym_8846
        refine ⟨(k - 1).toNat, ?_⟩
        rw [h2]
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have h5 : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
        rw [h5]
        ring
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    exact absurd hfe.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 aux_sym_5406) hΓ) hcos) hζ)
  · exact heq
  · exact absurd hs (right s hgt)

theorem AuxNs4325.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : AuxNs4325 δ) : AuxNs4325 δ' := by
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

theorem aux_lem_32545 (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → AuxNs4325 δ) :
    RiemannHypothesis :=
  of_complex_lem_239 fun δ hδ aux_sym_5513 =>
    complex_ne_zero_lem_5 hδ aux_sym_5513.le (h δ hδ aux_sym_5513)

end aux_sym_9833
