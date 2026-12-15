module

public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2510
import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq
import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureIncNs.sum_le_of_abs_lem_26 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' δ (R + 2 * δ) ∧ h.height_2 y' ≤ h.height_2 y ∧ dist y' y ≤ 2 * δ ∧
      |y'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 y') ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) + 2 * δ ∧
      ∀ ν : ArtinGaloisNs296 S, ν.CoreArithmeticNs3580 y' ≤ ν.CoreArithmeticNs3580 y +
        4 * δ * (matrixLinearDef_20 S ν.supp + ∑ p ∈ ν.supp, h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by
  have hy' : h.IsRat y R (h.height_2 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, h_step_hyp_40286, h_mem_hyp_3364, h_step_hyp_18508, h_deriv_hyp_20, h_lt_hyp_1256⟩ := AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_prop_lem hy' hδ le_rfl
  have hm := AnalyticZeroFree.Field.ConvexMeasureBasicNs2.convex_measure_eq_lem_1214 h.toExt
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := hy.mean
  have hyc : y.matrix_linear_eq_lem_3254 = y := AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy0
  have hdc : dist w.matrix_linear_eq_lem_3254 y ≤ 2 * δ := by
    have e := FilteredRingGrading.abs_le_lem_1176 hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, h_step_hyp_40286, ⟨h_mem_hyp_3364.1, h_mem_hyp_3364.2.1, h_mem_hyp_3364.2.2⟩, h_step_hyp_18508, h_deriv_hyp_20, h_lt_hyp_1256, ?_, ?_⟩
  · have e := ConvexMeasureNs1908.convex_measure_le_lem_900 w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) Chain2.o) := by
      intro p _
      have ho := (S p).abs_le_lem_1626 w.matrix_linear_eq_lem_3254 y (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm w) hy0
      rw [← (S p).artin_galois_exists_lem_540 w] at ho
      have hb := AnalyticZeroFree.abs_le_lem_404 (S p).norm_iff_lem (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm w) hy0 (ν.convex_measure_eq_lem_7024 p)
      have hbc : (S p).b w.matrix_linear_eq_lem_3254 (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).norm_iff_lem.convex_measure_eq_lem_1024 1 (-w.integrable_integral_eq_of_tendsto_lem) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.matrix_linear_eq_lem_3254 (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.matrix_linear_eq_lem_3254 y * dist (ν.n p) Chain2.o at hb
      rw [hbc] at hb
      have hlen := (S p).artin_galois_le_lem_98
      have core_arithmetic_exists_lem_828 : 0 ≤ dist (ν.n p) Chain2.o := dist_nonneg
      have e1 : dist w.matrix_linear_eq_lem_3254 y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.matrix_linear_eq_lem_3254 y * dist (ν.n p) Chain2.o ≤ 2 * δ * dist (ν.n p) Chain2.o :=
        mul_le_mul_of_nonneg_right hdc core_arithmetic_exists_lem_828
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have polynomial_rings_le_lem_1128 : 0 ≤ δ * dist (ν.n p) Chain2.o := mul_nonneg hδ.le core_arithmetic_exists_lem_828
      nlinarith
    have hwt : ∀ p : CoreArithmeticNs226 L, 0 ≤ h.galoisLogCardDef p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) Chain2.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) Chain2.o)) =
        ∑ p ∈ ν.supp, h.galoisLogCardDef p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.galoisLogCardDef p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [ArtinGaloisNs296.CoreArithmeticNs3580, matrixLinearDef_20]
    nlinarith [hs, hsplit, h_step_hyp_18508]

theorem ConvexMeasureReductionNs.artin_galois_le_lem_116 (h : ConvexMeasureReductionNs L) (y z : h.W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 (y ⊞₂ z)) ≤ norm_integral_eq_of_measurable_lem (absDef_564 y) + norm_integral_eq_of_measurable_lem (absDef_564 z) := by
  obtain ⟨h_log_hyp_246, -, hdy⟩ := h.artin_galois_eq_lem_2322 y
  obtain ⟨h_step_hyp_62912, -, h_norm_lt_hyp_44⟩ := h.artin_galois_eq_lem_2322 z
  have hN : ConvexMeasureConeNs14 (h.matrixMatrixDef_14 y ⊞₂ h.matrixMatrixDef_14 z) := h.convex_measure_prop_lem_88.2.1 _ _ h_log_hyp_246 h_step_hyp_62912
  have hp0 : absDef_564 (h.matrixMatrixDef_14 y ⊞₂ h.matrixMatrixDef_14 z) = 0 := (MatrixLinearNs370.convex_measure_iff_lem_368 _).1 hN
  calc norm_integral_eq_of_measurable_lem (absDef_564 (y ⊞₂ z)) ≤ norm_integral_eq_of_measurable_lem (absDef_564 (h.matrixMatrixDef_14 y ⊞₂ h.matrixMatrixDef_14 z)) + dist (y ⊞₂ z) (h.matrixMatrixDef_14 y ⊞₂ h.matrixMatrixDef_14 z) :=
        ConvexMeasureNs1908.convex_measure_le_lem_900 _ _
    _ = dist (y ⊞₂ z) (h.matrixMatrixDef_14 y ⊞₂ h.matrixMatrixDef_14 z) := by rw [hp0]; simp [norm_integral_eq_of_measurable_lem]
    _ ≤ dist y (h.matrixMatrixDef_14 y) + dist z (h.matrixMatrixDef_14 z) := convex_measure_eq_lem_7224 _ _ _ _
    _ = norm_integral_eq_of_measurable_lem (absDef_564 y) + norm_integral_eq_of_measurable_lem (absDef_564 z) := by rw [dist_comm y, hdy, dist_comm z, h_norm_lt_hyp_44]

end ArtinDedekindLSeries
