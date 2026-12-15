module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs522

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs130

theorem convex_measure_le_lem_2798 {w : CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : ConvexMeasureNs1988 w (Box fun _ : σ => Q)} {y : ConvexMeasureNs1988 w (Box fun _ : σ => q)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Le IsZmodZmodEqPred20 ξ y (δ * Real.sqrt (Fintype.card σ))) :
    Le IsZmodZmodEqPred20 (coreArithmeticDef_846 r ξ) (coreArithmeticDef_846 r y) (r * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) := by
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  have h1 := PolynomialRingsNs52.sqrt_sum_eq_lem fun l : Fin (r + 1) => PolynomialRingsNs52.convex_measure_eq_lem_1682 h (((r - (l : ℕ) : ℕ) : ℝ≥0))
  have h2 := PolynomialRingsNs52.convex_measure_eq_lem_6596 (PolynomialRingsNs52.convex_measure_eq_lem_4032 h1 (IsZmodPropPred2 σ r Q))
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred2 σ r q))
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h2 ?_
  have hbound : ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 ≤
      ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
    calc ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2
        ≤ ∑ _l : Fin (r + 1), ((r : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 := by
          gcongr with l
          exact_mod_cast Nat.sub_le r l
      _ = ((r : ℝ) + 1) * ((r : ℝ) ^ 2 * δ ^ 2 * (Fintype.card σ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          ring
      _ = ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2)
      ≤ Real.sqrt (((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = (r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1))) := Real.sqrt_sq (by positivity)

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs522
