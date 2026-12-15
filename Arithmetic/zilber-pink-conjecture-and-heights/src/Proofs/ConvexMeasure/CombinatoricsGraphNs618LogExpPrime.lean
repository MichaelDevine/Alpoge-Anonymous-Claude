module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsLogExpPrimeExistsPred : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    ConvexMeasureNs2052 ω S G → 100 ≤ T → T ^ c ≤ S → ω.CoreArithmeticNs198 Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end AnalyticZeroFree
