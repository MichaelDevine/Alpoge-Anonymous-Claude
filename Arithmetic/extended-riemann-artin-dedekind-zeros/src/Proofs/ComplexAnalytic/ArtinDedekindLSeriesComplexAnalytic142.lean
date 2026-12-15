module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSum
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart3
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace ArtinDedekindLSeries

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def complexAnalyticDef_142 (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def complexAnalyticDef_84 (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def ConvexMeasureNs50.cardSumDef_6 (D : ConvexMeasureNs50 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    complexAnalyticDef_84 ξ h s

end ArtinDedekindLSeries
