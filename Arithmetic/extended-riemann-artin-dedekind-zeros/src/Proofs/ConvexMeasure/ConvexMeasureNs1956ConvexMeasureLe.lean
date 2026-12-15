module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1956

open AnalyticZeroFree PlacedTensorLiouville ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_lem_3818 {β : ℝ} {r : ℕ} (l : Fin (convexMeasureDef_68 β r + 1)) : convexMeasureDef_380 β r l ≤ 1 := by
  unfold convexMeasureDef_380
  have hle : convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
  rcases Nat.eq_zero_or_pos (convexMeasureDef_276 β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem convex_measure_prop_lem_442 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => Q)} {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le IsZmodZmodEqPred20 ξ y δ) :
    Le IsZmodZmodEqPred20 (artinGaloisDef_42 (β := β) ξ) (artinGaloisDef_42 (β := β) y) (δ * Real.sqrt (convexMeasureDef_68 β r + 1)) := by
  have hl : ∀ l : Fin (convexMeasureDef_68 β r + 1), Le IsZmodZmodEqPred20 (ξ.smul (convexMeasureDef_380 β r l)) (y.smul (convexMeasureDef_380 β r l)) δ := by
    intro l
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h _) ?_
    have h1 : ((convexMeasureDef_380 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast convex_measure_le_lem_3818 l
    have h0 : (0 : ℝ) ≤ convexMeasureDef_380 β r l := (convexMeasureDef_380 β r l).2
    nlinarith
  have hc := PolynomialRingsNs52.convex_measure_eq_lem_4032 (PolynomialRingsNs52.convex_measure_eq_lem_6596 (PolynomialRingsNs52.sqrt_sum_eq_lem hl) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) q)))
    (convexMeasureDef_354 (Φ := Φ) (β := β) (r := r) Q)
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1956
