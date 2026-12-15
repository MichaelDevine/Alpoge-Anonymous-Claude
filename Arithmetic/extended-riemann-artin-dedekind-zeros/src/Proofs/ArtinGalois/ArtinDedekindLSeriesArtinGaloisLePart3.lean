module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2412

theorem artin_galois_le_lem_704 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_600 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (s : Finset σ) (u v : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_704 u v s.toList

theorem artin_galois_eq_lem_7286 {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : towerBound → (α ⊕ β → Γ) × Φ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) : MatrixLinearNs1134 fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 ArtinDedekindLSeries.PolynomialRingsNs52.matrix_linear_eq_lem_9628 Z IsConvexMeasureExistsPred82
  have h₂ := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 ArtinDedekindLSeries.PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h₂

end ArtinGaloisNs2412

end ArtinDedekindLSeries
