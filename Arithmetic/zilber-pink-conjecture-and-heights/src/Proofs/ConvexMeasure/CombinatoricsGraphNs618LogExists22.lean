module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

theorem log_exists_lem_22 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (A.primeDef_126 P w) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ≤ δ ∧
        dist y z ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P z) + δ := by
  obtain ⟨w, h1, h2, -, h3⟩ := log_exists_lem_28 hA ω hS hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨w, h1, h2, h3⟩

end AnalyticZeroFree
