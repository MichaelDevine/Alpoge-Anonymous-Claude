module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_prop_of_prime_zmod_lem_8 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (w.cone_2 P n a E) := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h
  · have hN : ConvexMeasureConeNs14 (primeZmodDef_20 (w.sys P h) n a E) := (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h) ha).coreArithmeticDef_824 E hE
    rw [convex_measure_iff_lem_368] at hN ⊢
    rw [← AnalyticZeroFree.convex_measure_eq_lem_2288, hN, Core.convex_measure_eq_zero_lem_332]
  · intro q _
    simp

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600
