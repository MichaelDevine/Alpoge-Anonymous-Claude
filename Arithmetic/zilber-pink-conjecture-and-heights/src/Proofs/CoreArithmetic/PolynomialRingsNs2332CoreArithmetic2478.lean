module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville CoreArithmeticNs3666

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem core_arithmetic_prop_lem_2478 (g : FilteredRingGrading L → FilteredRingGrading L) (hg : Isometry g) (prod_prop_lem : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F ArtinGaloisNs1316 : FilteredRingGrading L} {o h_eq_hyp_7248 : ℝ} (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs F ArtinGaloisNs1316) (hy : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 y)
    (hu : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 u) (constantH : g F = F) (polynomial_rings_eq_lem_5492 : tensorLiouvilleDef_126 y F = 0) (huF : tensorLiouvilleDef_126 u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (h_step_hyp_306 : tensorLiouvilleDef_126 y u ≤ tensorLiouvilleDef_126 u (g y) + h_eq_hyp_7248) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * h_eq_hyp_7248 + 2 * o * (norm_integral_eq_of_measurable_lem ((y ⊞₂ u) ⊞₂ F) + norm_integral_eq_of_measurable_lem u) := by
  obtain ⟨p, hp⟩ : ∃ p : FilteredRingGrading L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have h_step_hyp_16176 : ∀ x, norm_integral_eq_of_measurable_lem (g x) = norm_integral_eq_of_measurable_lem x := fun x => by
    unfold norm_integral_eq_of_measurable_lem
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, convex_measure_eq_lem_5090 y u, h_eq_hyp_3362.convex_measure_eq_lem_1594 hu hy, convex_measure_eq_lem_5090 u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, h_eq_hyp_3362.convex_measure_eq_lem_1594 hy hu]
  have h_step_hyp_8082 : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, prod_prop_lem]
  have h_step_hyp_50892 : tensorLiouvilleDef_126 F (y ⊞₂ u) = 0 := by
    rw [h_eq_hyp_3362.convex_measure_eq_lem_5946 hy hu, convex_measure_eq_lem_500 F y, convex_measure_eq_lem_500 F u, polynomial_rings_eq_lem_5492, huF]; ring
  have hp2 : norm_integral_eq_of_measurable_lem p ^ 2 = norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem F ^ 2 + 2 * tensorLiouvilleDef_126 y u := by
    rw [hp, convex_measure_le_lem_3988 (y ⊞₂ u) F, convex_measure_eq_lem_500 (y ⊞₂ u) F, h_step_hyp_50892, convex_measure_le_lem_3988 y u]; ring
  have hA : tensorLiouvilleDef_126 (y ⊞₂ F) p = norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 y u := by
    rw [e1, CoreArithmeticNs2318.convex_measure_eq_lem_2582, convex_measure_le_lem_3988, convex_measure_eq_lem_500 (y ⊞₂ F) u, h_eq_hyp_3362.convex_measure_le_lem_3684 hy hu, polynomial_rings_eq_lem_5492, huF,
      convex_measure_eq_lem_500 u y]; ring
  have hB : tensorLiouvilleDef_126 (g p) (g (y ⊞₂ F)) = tensorLiouvilleDef_126 (y ⊞₂ F) p := by rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5552 hg h0]
  have hC : tensorLiouvilleDef_126 (g p) (g (y ⊞₂ F)) - tensorLiouvilleDef_126 (g p) (y ⊞₂ F) ≤ norm_integral_eq_of_measurable_lem p * o := by
    have h := convex_measure_le_lem_66 (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [h_step_hyp_16176] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (convex_measure_eq_zero_lem_728 _))
  have hD : tensorLiouvilleDef_126 (g p) (y ⊞₂ F) + tensorLiouvilleDef_126 (g p) u ≤ tensorLiouvilleDef_126 (g p) p := by
    have h := convex_measure_le_lem_3684 (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : tensorLiouvilleDef_126 u (g y) + tensorLiouvilleDef_126 u (g (u ⊞₂ F)) ≤ tensorLiouvilleDef_126 u (g p) := by
    rw [h_step_hyp_8082]; exact convex_measure_le_lem_3684 _ _ _
  have hF : tensorLiouvilleDef_126 u (u ⊞₂ F) - tensorLiouvilleDef_126 u (g (u ⊞₂ F)) ≤ norm_integral_eq_of_measurable_lem u * o := by
    have h := convex_measure_le_lem_66 u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (convex_measure_eq_zero_lem_728 _))
  have hG : tensorLiouvilleDef_126 u (u ⊞₂ F) = norm_integral_eq_of_measurable_lem u ^ 2 := by rw [CoreArithmeticNs2318.convex_measure_eq_lem_2582, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * norm_integral_eq_of_measurable_lem p ^ 2 - 2 * tensorLiouvilleDef_126 (g p) p := by
    rw [abs_le_lem_16, h_step_hyp_16176, convex_measure_eq_lem_500]; ring
  have hcu : tensorLiouvilleDef_126 (g p) u = tensorLiouvilleDef_126 u (g p) := convex_measure_eq_lem_500 _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, h_step_hyp_306]

theorem core_arithmetic_prop_lem_538 (g : FilteredRingGrading L → FilteredRingGrading L) (hg : Isometry g) (prod_prop_lem : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F ArtinGaloisNs1316 a convexMeasureDef_756 C IsMatrixLinearNeZeroPred50 h_step_hyp_4382 h_mem_hyp_4126 h_step_hyp_37074 : FilteredRingGrading L} {h_eq_hyp_6526 κ H υ : ℝ} (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs F ArtinGaloisNs1316)
    (hy : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 y) (hu : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 u) (constantH : g F = F)
    (h_le_hyp_286 : FilteredRingGrading.ConvexMeasureShiftNs h_mem_hyp_4126 h_step_hyp_37074) (h_eq_hyp_4020 : FilteredRingGrading.WittSubspacePointsNs4 h_mem_hyp_4126 h_step_hyp_37074 ((y ⊞₂ u) ⊞₂ F)) (h_step_hyp_37678 : FilteredRingGrading.WittSubspacePointsNs4 h_mem_hyp_4126 h_step_hyp_37074 convexMeasureDef_756)
    (h_eq_hyp_7690 : dist (g a ⊞₂ h_mem_hyp_4126) (convexMeasureDef_756 ⊞₂ h_mem_hyp_4126) ≤ h_eq_hyp_6526) (hC : convexMeasureDef_756 ⊞₂ C = IsMatrixLinearNeZeroPred50 ⊞₂ F) (h_step_hyp_47076 : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 IsMatrixLinearNeZeroPred50)
    (h_step_hyp_12886 : FilteredRingGrading.ConvexMeasureShiftNs IsMatrixLinearNeZeroPred50 h_step_hyp_4382) (h1 : 0 ≤ tensorLiouvilleDef_126 F a) (h2 : 0 ≤ tensorLiouvilleDef_126 y C) (h3 : 0 ≤ tensorLiouvilleDef_126 u C) (h4 : 0 ≤ tensorLiouvilleDef_126 u h_step_hyp_4382)
    (h5 : 0 ≤ tensorLiouvilleDef_126 F h_step_hyp_4382) (polynomial_rings_eq_lem_5492 : tensorLiouvilleDef_126 y F ≤ 0) (huF : tensorLiouvilleDef_126 u F ≤ 0) (hκ : norm_integral_eq_of_measurable_lem F ^ 2 - κ ≤ tensorLiouvilleDef_126 F C) (hH : -H ≤ tensorLiouvilleDef_126 y h_step_hyp_4382) (h_mem_hyp_920 : υ ≤ tensorLiouvilleDef_126 u a) :
    tensorLiouvilleDef_126 y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * norm_integral_eq_of_measurable_lem a +
      h_eq_hyp_6526 * norm_integral_eq_of_measurable_lem ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : FilteredRingGrading L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at h_eq_hyp_4020 ⊢
  have h_step_hyp_16176 : ∀ x, norm_integral_eq_of_measurable_lem (g x) = norm_integral_eq_of_measurable_lem x := fun x => by
    unfold norm_integral_eq_of_measurable_lem
    rw [← hg.dist_eq x 0, h0]
  have hpk : FilteredRingGrading.WittSubspacePointsNs4 F ArtinGaloisNs1316 p := by rw [hp]; exact h_eq_hyp_3362.convex_measure_eq_lem_6714 (h_eq_hyp_3362.convex_measure_eq_lem_6714 hy hu) h_eq_hyp_3362.convex_measure_eq_lem_3640
  have s1 : tensorLiouvilleDef_126 a y + tensorLiouvilleDef_126 a u ≤ tensorLiouvilleDef_126 a p := by
    have h := convex_measure_le_lem_3684 a y u
    have h' := convex_measure_le_lem_3684 a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ tensorLiouvilleDef_126 a F := by rw [convex_measure_eq_lem_500]; exact h1
    linarith
  have s2 : tensorLiouvilleDef_126 a p = tensorLiouvilleDef_126 (g a) (g p) := (convex_measure_eq_lem_5552 hg h0 a p).symm
  have witt_subspace_eq_lem_2272 : tensorLiouvilleDef_126 (g a) (g p) - tensorLiouvilleDef_126 (g a) p ≤ dist p (g p) * norm_integral_eq_of_measurable_lem a := by
    have h := convex_measure_le_lem_66 (g a) (g p) p
    rw [h_step_hyp_16176, dist_comm] at h
    linarith [mul_comm (norm_integral_eq_of_measurable_lem a) (dist p (g p))]
  have witt_subspace_eq_lem_3180 : tensorLiouvilleDef_126 p (g a) ≤ tensorLiouvilleDef_126 p convexMeasureDef_756 + h_eq_hyp_6526 * norm_integral_eq_of_measurable_lem p := by
    have h := convex_measure_le_lem_3684 p (g a) h_mem_hyp_4126
    have h' := convex_measure_le_lem_66 p (g a ⊞₂ h_mem_hyp_4126) (convexMeasureDef_756 ⊞₂ h_mem_hyp_4126)
    have h'' := h_le_hyp_286.convex_measure_le_lem_3684 h_step_hyp_37678 h_eq_hyp_4020
    have h_eq_hyp_1048 := mul_le_mul_of_nonneg_left h_eq_hyp_7690 (convex_measure_eq_zero_lem_728 p)
    linarith [mul_comm (norm_integral_eq_of_measurable_lem p) h_eq_hyp_6526]
  have witt_subspace_le_lem_560 : tensorLiouvilleDef_126 p convexMeasureDef_756 + tensorLiouvilleDef_126 p C ≤ tensorLiouvilleDef_126 p IsMatrixLinearNeZeroPred50 + tensorLiouvilleDef_126 p F := by
    have h := convex_measure_le_lem_3684 p convexMeasureDef_756 C
    rw [hC, h_eq_hyp_3362.convex_measure_le_lem_3684 h_step_hyp_47076 hpk] at h
    exact h
  have core_arithmetic_eq_lem_5898 := h_step_hyp_12886.convex_measure_iff_lem_230 p
  have val_mem_lem_44 : tensorLiouvilleDef_126 p F ≤ norm_integral_eq_of_measurable_lem F ^ 2 := by
    have h : tensorLiouvilleDef_126 F p = norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 F (y ⊞₂ u) := by
      rw [hp, convex_measure_eq_lem_5090 (y ⊞₂ u) F, CoreArithmeticNs2318.convex_measure_eq_lem_2582]
    rw [h_eq_hyp_3362.convex_measure_eq_lem_5946 hy hu, convex_measure_eq_lem_500 F y, convex_measure_eq_lem_500 F u] at h
    rw [convex_measure_eq_lem_500]; linarith
  have h_eq_hyp_2210 : norm_integral_eq_of_measurable_lem F ^ 2 - κ ≤ tensorLiouvilleDef_126 p C := by
    have h := convex_measure_le_lem_3684 C (y ⊞₂ u) F
    have h' := convex_measure_le_lem_3684 C y u
    rw [← hp] at h
    linarith [convex_measure_eq_lem_500 C y, convex_measure_eq_lem_500 C u, convex_measure_eq_lem_500 C F, convex_measure_eq_lem_500 C p]
  have h_eq_hyp_860 : -H ≤ tensorLiouvilleDef_126 p h_step_hyp_4382 := by
    have h := convex_measure_le_lem_3684 h_step_hyp_4382 (y ⊞₂ u) F
    have h' := convex_measure_le_lem_3684 h_step_hyp_4382 y u
    rw [← hp] at h
    linarith [convex_measure_eq_lem_500 h_step_hyp_4382 y, convex_measure_eq_lem_500 h_step_hyp_4382 u, convex_measure_eq_lem_500 h_step_hyp_4382 F, convex_measure_eq_lem_500 h_step_hyp_4382 p]
  have c1 : tensorLiouvilleDef_126 a y = tensorLiouvilleDef_126 y a := convex_measure_eq_lem_500 _ _
  have c2 : tensorLiouvilleDef_126 a u = tensorLiouvilleDef_126 u a := convex_measure_eq_lem_500 _ _
  have matrix_linear_eq_lem_12938 : tensorLiouvilleDef_126 (g a) p = tensorLiouvilleDef_126 p (g a) := convex_measure_eq_lem_500 _ _
  linarith

end AnalyticZeroFree.Field.PolynomialRingsNs2332
