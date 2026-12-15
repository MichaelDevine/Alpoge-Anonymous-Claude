module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticNs3832
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.FieldAbsNeZero
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart29
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1090
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem artin_galois_le_lem_406 {u u' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (y : h.W.M.F) : tensorLiouvilleDef_126 (S.zmodZmodDef u) (S.zmodZmodDef y) ≤ -tensorLiouvilleDef_126 u' y := by
  have hu0 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu
  have h_ne_zero_hyp_660 := Quantitative.CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 hu'
  have hmM : mass_2 (h.W.M.Sub Unit) = 1 := S.norm_iff_lem.convex_measure_eq_lem_1214
  have h_abs_hyp_162 : mass_2 (S.R.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact S.res.val_fld_6486
  have h_eq_zero_hyp_116 : (S.res.primeDef_126 u).integrable_integral_eq_of_tendsto_lem = 0 := (CoreArithmeticNs2216.convex_measure_eq_lem_1674 S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red U)) (S.res.primeDef_126 u) ≤ -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) u' := by
    intro U
    have e := convex_measure_eq_lem_4052 S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' h_eq_hyp_3362 (S.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) (S.norm_iff_lem.abs_eq_zero_lem_218 (FilteredRingGrading.propIndicator U) (FilteredRingGrading.propIndicator U)).2.1
    have polynomial_rings_eq_lem_4406 := (S.norm_iff_lem.convex_measure_eq_zero_lem_526 (h.W.F x') (FilteredRingGrading.propIndicator U)).1
    have c1 := FilteredRingGrading.convex_measure_eq_lem_3122 h_abs_hyp_162 (S.res.primeDef_126 (h.W.F x)) (FilteredRingGrading.propIndicator (S.res.red U))
    have c2 := FilteredRingGrading.convex_measure_eq_lem_3122 hmM (h.W.F x') (FilteredRingGrading.propIndicator U)
    rw [h_eq_zero_hyp_116, zero_mul, sub_zero] at c1
    rw [h_ne_zero_hyp_660, zero_mul, sub_zero] at c2
    rw [convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator (S.res.red U)), convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator U)]
    change S.norm_iff_lem.b (h.W.F x) (S.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) + S.norm_iff_lem.b (h.W.F x') (S.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) ≤ 0 at hl
    linarith
  have ftop : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red ⊤)) (S.res.primeDef_126 u) = 0 := by
    rw [S.res.witt_subspace_eq_lem_2762, FilteredRingGrading.convex_measure_eq_lem_2104, h_eq_zero_hyp_116]
  have matrix_linear_eq_lem_2878 : -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_2104, h_ne_zero_hyp_660, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → tensorLiouvilleDef_126 (S.res.primeDef_126 u) (S.res.primeDef_126 z) ≤ -tensorLiouvilleDef_126 u' z := by
    intro z hz
    have e1 : FilteredRingGrading.integralDef_30 (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) (S.res.primeDef_126 u)) (S.res.primeDef_126 z) =
        FilteredRingGrading.integralDef_30 (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red T)) (S.res.primeDef_126 u)) z := by
      unfold FilteredRingGrading.integralDef_30
      simp only [CoreArithmeticNs2216.convex_measure_eq_lem_2754, S.res.witt_subspace_eq_lem_2762]
    have e2 : FilteredRingGrading.integralDef_30 (fun T => -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) u') z = -FilteredRingGrading.integralDef_30 (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) u') z := by
      unfold FilteredRingGrading.integralDef_30
      have hr : ∀ a : ℝ, -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) u' - -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ⊤) u' =
          -(tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) u' - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := ConvexMeasureNs2080.convex_measure_le_lem_1812 (f := fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red T)) (S.res.primeDef_126 u))
      (g := fun T => -tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) u')
      (by simp only [CoreArithmeticNs2216.matrix_le_lem_152, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
      (by simp only [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, matrix_linear_eq_lem_2878, sub_zero]; exact pt (z.step a))
    rw [convex_measure_eq_lem_500 (S.res.primeDef_126 u), FilteredRingGrading.convex_measure_lt_lem_368, e1, convex_measure_eq_lem_500 u', FilteredRingGrading.convex_measure_lt_lem_368, ← e2]
    exact hm
  show tensorLiouvilleDef_126 (S.res.primeDef_126 u) (S.res.primeDef_126 y) ≤ -tensorLiouvilleDef_126 u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm_integral_eq_of_measurable_lem u + norm_integral_eq_of_measurable_lem u' + 1 with hK
  have hK0 : 0 < K := by have := convex_measure_eq_zero_lem_728 u; have := convex_measure_eq_zero_lem_728 u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp FilteredRingGrading.abs_eq_lem_816 y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := AnalyticZeroFree.convex_measure_le_lem_66 (S.res.primeDef_126 y) (S.res.primeDef_126 y₀) (S.res.primeDef_126 u)
  have hdr : dist (S.res.primeDef_126 y) (S.res.primeDef_126 y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact CoreArithmeticNs2216.core_arithmetic_le_of_prime_lem_46 S.res y y₀
  rw [(CoreArithmeticNs2216.convex_measure_eq_lem_1674 S.res u).2] at h1
  have h2 := AnalyticZeroFree.convex_measure_le_lem_66 y y₀ u'
  rw [dist_comm y y₀] at h2
  have h_eq_hyp_2426 := convex_measure_eq_zero_lem_728 u
  have h3 : dist (S.res.primeDef_126 y) (S.res.primeDef_126 y₀) * norm_integral_eq_of_measurable_lem u ≤ dist y₀ y * norm_integral_eq_of_measurable_lem u := mul_le_mul_of_nonneg_right hdr h_eq_hyp_2426
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [convex_measure_eq_lem_500 (S.res.primeDef_126 u) (S.res.primeDef_126 y), convex_measure_eq_lem_500 (S.res.primeDef_126 u) (S.res.primeDef_126 y₀)] at *
  rw [convex_measure_eq_lem_500 u' y, convex_measure_eq_lem_500 u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * norm_integral_eq_of_measurable_lem u + dist y₀ y * norm_integral_eq_of_measurable_lem u' + dist y₀ y := by rw [hK]; ring
  have h_eq_hyp_8490 : tensorLiouvilleDef_126 (S.res.primeDef_126 y) (S.res.primeDef_126 u) - tensorLiouvilleDef_126 (S.res.primeDef_126 y₀) (S.res.primeDef_126 u) ≤
      dist (S.res.primeDef_126 y) (S.res.primeDef_126 y₀) * norm_integral_eq_of_measurable_lem u := h1
  have h2' : tensorLiouvilleDef_126 y u' - tensorLiouvilleDef_126 y₀ u' ≤ dist y₀ y * norm_integral_eq_of_measurable_lem u' := h2
  have h_deriv_hyp_28 : tensorLiouvilleDef_126 (S.res.primeDef_126 y₀) (S.res.primeDef_126 u) ≤ -tensorLiouvilleDef_126 y₀ u' := h0
  have s1 : tensorLiouvilleDef_126 (S.res.primeDef_126 y) (S.res.primeDef_126 u) ≤ tensorLiouvilleDef_126 (S.res.primeDef_126 y₀) (S.res.primeDef_126 u) + dist y₀ y * norm_integral_eq_of_measurable_lem u := by
    linarith [h_eq_hyp_8490, h3]
  have s2 : -tensorLiouvilleDef_126 y₀ u' ≤ -tensorLiouvilleDef_126 y u' + dist y₀ y * norm_integral_eq_of_measurable_lem u' := by linarith [h2']
  have witt_subspace_eq_lem_2272 : dist y₀ y * norm_integral_eq_of_measurable_lem u + dist y₀ y * norm_integral_eq_of_measurable_lem u' ≤ ε := by linarith [h4, h5, core_arithmetic_exists_lem_828]
  show tensorLiouvilleDef_126 (S.res.primeDef_126 y) (S.res.primeDef_126 u) ≤ -tensorLiouvilleDef_126 y u' + ε
  linarith [s1, s2, witt_subspace_eq_lem_2272, h_deriv_hyp_28]

theorem artin_galois_prop_lem_1314 {u u' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u') :
    FilteredRingGrading.ConvexMeasureShiftNs (S.zmodZmodDef u) (S.zmodZmodDef u') := by
  have core_arithmetic_eq_lem_15176 : tensorLiouvilleDef_126 (S.res.primeDef_126 u) (S.res.primeDef_126 u') ≤ -tensorLiouvilleDef_126 u' u' := artin_galois_le_lem_406 S hu hu' h_eq_hyp_3362 u'
  have hk := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 u').1 h_eq_hyp_3362.convex_measure_eq_lem_1652
  unfold CoreArithmeticNs2216.primeDef_126 at core_arithmetic_eq_lem_15176
  have key := (FilteredRingGrading.convex_measure_le_lem_168 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 u u').1
  have e : tensorLiouvilleDef_126 (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 u)
      (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 u') = tensorLiouvilleDef_126 u u' := by
    rw [convex_measure_eq_lem_500 u' u] at hk
    linarith
  show FilteredRingGrading.ConvexMeasureShiftNs (S.res.primeDef_126 u) (S.res.primeDef_126 u')
  unfold CoreArithmeticNs2216.primeDef_126
  exact h_eq_hyp_3362.convex_measure_prop_lem_10 _ _ _ (FilteredRingGrading.convex_measure_eq_lem_2630 _ _ _ e)

theorem artin_galois_eq_lem_10246 {u u' y : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (hk : FilteredRingGrading.WittSubspacePointsNs4 u u' y) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.zmodZmodDef u) (S.zmodZmodDef u') (S.zmodZmodDef y) ∧ tensorLiouvilleDef_126 (S.zmodZmodDef y) (S.zmodZmodDef u) = tensorLiouvilleDef_126 y u ∧
      S.zmodZmodDef (y ⊞₂ u) = S.zmodZmodDef y ⊞₂ S.zmodZmodDef u := by
  have hr : FilteredRingGrading.ConvexMeasureShiftNs (S.res.primeDef_126 u) (S.res.primeDef_126 u') := artin_galois_prop_lem_1314 S hu hu' h_eq_hyp_3362
  show FilteredRingGrading.WittSubspacePointsNs4 (S.res.primeDef_126 u) (S.res.primeDef_126 u') (S.res.primeDef_126 y) ∧ tensorLiouvilleDef_126 (S.res.primeDef_126 y) (S.res.primeDef_126 u) = tensorLiouvilleDef_126 y u ∧
    S.res.primeDef_126 (y ⊞₂ u) = S.res.primeDef_126 y ⊞₂ S.res.primeDef_126 u
  unfold CoreArithmeticNs2216.primeDef_126 at hr ⊢
  have key : ∀ a b : h.W.M.F, tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 a)
      (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 b) :=
    fun a b => (FilteredRingGrading.convex_measure_le_lem_168 _ (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 a b).1
  have core_arithmetic_exists_lem_758 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).1 hk
  have hle := hr.convex_measure_iff_lem_230 (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 y)
  have h1 := key y u
  have h2 := key y u'
  have hip : tensorLiouvilleDef_126 (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 y)
      (FilteredRingGrading.convex_measure_prop_lem_10 (S.res.red (κ := Unit)) (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 u) = tensorLiouvilleDef_126 y u := by linarith
  refine ⟨(hr.polynomial_rings_iff_lem_330 _).2 (by linarith), hip, ?_⟩
  exact FilteredRingGrading.convex_measure_eq_lem_5756 _ (fun U => S.res.convex_measure_eq_lem_6836 U) S.res.witt_subspace_eq_lem_2762 y u hip

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1090
