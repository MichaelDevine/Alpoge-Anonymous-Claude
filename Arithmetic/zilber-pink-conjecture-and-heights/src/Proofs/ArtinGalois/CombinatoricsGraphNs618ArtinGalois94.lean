module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1760.ArtinGaloisNs902

open PlacedTensorLiouville CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_94 (p : CoreArithmeticNs226 L) : ℝ≥0 := (((p.1.P : ℕ) ^ (artinGaloisDef_1386 p - 1) : ℕ) : ℝ≥0)

theorem artin_galois_le_lem_1528 (p : CoreArithmeticNs226 L) : (artinGaloisDef_94 p : ℝ) = artinGaloisDef_1616 p := by
  simp [artinGaloisDef_94, artinGaloisDef_1616, artinGaloisDef_310]

theorem artin_galois_le_lem_504 (p : CoreArithmeticNs226 L) : 1 ≤ artinGaloisDef_1616 p := (ArtinGaloisNs416.log_card_le_lem_156 p).1

theorem convex_measure_eq_zero_lem_706 {L' : Type} [CoreArithmeticExtendNs4 L'] {x x' : FilteredRingGrading L'} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (t : ℝ≥0) :
    FilteredRingGrading.ConvexMeasureShiftNs (t • x) (t • x') := by
  unfold FilteredRingGrading.ConvexMeasureShiftNs at *
  rw [← convex_measure_eq_lem_5054, h, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

theorem convex_measure_eq_lem_3316 {L' : Type} [CoreArithmeticExtendNs4 L'] {x x' z : FilteredRingGrading L'} (h : FilteredRingGrading.WittSubspacePointsNs4 x x' z) (t : ℝ≥0) :
    FilteredRingGrading.WittSubspacePointsNs4 (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold FilteredRingGrading.ConvexMeasureShiftNs2 at *
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, h', mul_zero]

theorem combinatorics_graph_le_lem_3158 {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1760.ArtinGaloisNs902
