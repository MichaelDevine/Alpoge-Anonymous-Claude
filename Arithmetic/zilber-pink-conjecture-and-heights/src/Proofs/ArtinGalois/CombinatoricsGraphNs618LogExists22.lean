module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_exists_lem_22 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.artinGaloisDef_1328 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (w.zmodZmodDef P v) (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P z) ≤ δ ∧
        dist y z ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := log_exists_lem_28 w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end AnalyticZeroFree.Field.Quantitative
