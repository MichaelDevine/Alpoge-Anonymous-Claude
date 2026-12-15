module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisNs38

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

theorem IsRat.convex_measure_prop_lem_1232 {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [FilteredRingGrading.integral_le_lem_12, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.convex_measure_eq_lem_1554 ξ 0 y
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem core_arithmetic_prop_lem_3780 {z : A.M.F} {R' : ℝ} (h : IsConvexMeasureEqPred84 z 1 R') : ConvexMeasureNs2026.ConvexMeasureNs836 z ⌈R'⌉₊ := by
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

theorem abs_exists_lem_426 (hA : d.IsLogLePred30 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs2026.ConvexMeasureNs836 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := by linarith
  have hy' := AnalyticZeroFree.IsRat.convex_measure_prop_lem_1232 hy l.toNNReal
  rw [Real.coe_toNNReal _ h_ne_zero_hyp_608] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_eq_hyp_8354, -⟩ := abs_exists_lem_114 hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, core_arithmetic_prop_lem_3780 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_ne_zero_hyp_608 (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end AnalyticZeroFree
