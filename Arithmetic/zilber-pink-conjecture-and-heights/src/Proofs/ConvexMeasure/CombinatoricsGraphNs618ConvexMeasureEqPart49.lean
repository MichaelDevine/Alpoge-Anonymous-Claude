module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_of_zmod_lem_394 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : towerBound → ZMod ((P : ℕ) ^ n)} {V : towerBound → 𝓞 L} (h : w.ConvexMeasureNs1418 P n τ E V) :
    w.CombinatoricsGraphNs150 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨AnalyticZeroFree.witt_subspace_eq_of_zmod_lem_30 h.1, fun _ => h.2⟩

theorem convex_measure_eq_of_zmod_lem_598 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : towerBound → ZMod ((P : ℕ) ^ n)} {V V' : towerBound → 𝓞 L} (h : w.ConvexMeasureNs1418 P n τ E V) (h' : w.ConvexMeasureNs1418 P n τ E' V')
    (hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    w.CombinatoricsGraphNs150 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨AnalyticZeroFree.convex_measure_eq_lem_4882 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem CombinatoricsGraphNs232.log_sqrt_le_of_measurable_prime_lem (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : towerBound → ZMod (P : ℕ)} (he : MatrixLinearNs1134 e) :
    norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P γ e) ≤ Real.sqrt (Real.log P) :=
  AnalyticZeroFree.CombinatoricsGraphNs232.log_sqrt_le_of_measurable_prime_lem w.combinatoricsGraphDef_32 P h_step_hyp_26646 hγ he

end AnalyticZeroFree.Field.Quantitative
