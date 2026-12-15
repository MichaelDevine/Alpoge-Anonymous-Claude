module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsExists114
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisNs38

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

theorem IsRat.convex_measure_prop_lem_1232 {w : CombinatoricsGraphNs232 L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem core_arithmetic_prop_lem_3780 {w : CombinatoricsGraphNs232 L} {z : w.W.M.F} {R' : ℝ} (h : IsConvexMeasureEqPred84 z 1 R') : ConvexMeasureNs2026.ConvexMeasureNs836 z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem abs_exists_lem_426 (w : CombinatoricsGraphNs232 L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs2026.ConvexMeasureNs836 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧
      w.height_2 z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := by linarith
  have h_step_hyp_14068 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (ConvexMeasureNs826.matrixLinearDef_900 (M := w.W.M)) h2
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.card_eq_lem_38, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.convex_measure_prop_lem_1232 hy l.toNNReal
  rw [Real.coe_toNNReal _ h_ne_zero_hyp_608] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_eq_hyp_8354, -⟩ := abs_exists_lem_114 w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, core_arithmetic_prop_lem_3780 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_ne_zero_hyp_608 h_step_hyp_14068
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end AnalyticZeroFree.Field.Quantitative
