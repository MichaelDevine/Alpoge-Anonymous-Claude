module
public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def IsLinearRecurrenceExistsPred2 (sc : CoreArithmeticNs3364) (τ' : ℝ) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → sc.ω.ConvexMeasureNs2124 e fun P =>
    ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      (∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.primeDef_126 P (y.Y X)) ((w.core P).convexMeasureDef_4 (yp P E)) ≤ e

def IsSumLtPred18 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.absDef_114 i).indicator 1 μ else 0

def IsSumLtPred10 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.absDef_114 i).indicator 1 μ
    else 0

def IsSumLtPred8 (g : CoreArithmeticNs2422) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.absDef_114 i).indicator 1 μ

end ArtinDedekindLSeries.Full
