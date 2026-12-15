module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure92

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

def IsLogSqrtExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ → 2 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → Real.log G ≤ CoreArithmeticNs428 →
    Real.log Y ≤ CoreArithmeticNs428 → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * CoreArithmeticNs428 ^ c) (10 * N / S)

end AnalyticZeroFree.Field.Quantitative
