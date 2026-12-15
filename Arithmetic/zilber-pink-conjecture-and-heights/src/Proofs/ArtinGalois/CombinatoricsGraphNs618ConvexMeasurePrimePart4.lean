module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe642

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
namespace ConvexMeasureNs346
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_prime_lem_56 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.ConvexMeasureNs74 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end ConvexMeasureNs346
end AnalyticZeroFree.Field.Quantitative
