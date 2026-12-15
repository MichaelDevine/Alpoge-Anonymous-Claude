module

public import Proofs.ConvexMeasure.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.FieldAbsNeZero
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart29
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart56

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisConeNs2

open MeasureTheory Set
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L}

theorem integral_eq_lem_410 {cp : ArtinGaloisStruct10 h.toExt} (S : ConvexMeasureIncNs h cp p) {x z : h.W.M.F} (hxz : x.integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem)
    {v : h.W.M.F} {R : ℝ} (core_arithmetic_eq_lem_15176 : FilteredRingGrading.ConvexMeasureNs78 v R) (hfin : (range v.step).Finite) :
    tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef v) - tensorLiouvilleDef_126 (S.zmodZmodDef z) (S.zmodZmodDef v) =
      ∫ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red (v.step a))) (S.zmodZmodDef x) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red (v.step a))) (S.zmodZmodDef z)) := by
  have h_step_hyp_62116 : (S.zmodZmodDef x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := (S.res.convex_measure_eq_lem_1674 x).1
  have h_norm_le_hyp_160 : (S.zmodZmodDef z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := (S.res.convex_measure_eq_lem_1674 z).1
  have hanti : Antitone (S.zmodZmodDef v).step := (S.zmodZmodDef v).anti
  have hfr : (range (S.zmodZmodDef v).step).Finite := by
    have : range (S.zmodZmodDef v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.convex_measure_eq_lem_2754]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.zmodZmodDef v).step a = ⊤ := fun a ha => by
    rw [CoreArithmeticNs2216.convex_measure_eq_lem_2754, core_arithmetic_eq_lem_15176.low a ha]; exact S.res.witt_subspace_eq_lem_2762
  have high : ∀ a ≥ R + 1, (S.zmodZmodDef v).step a = ⊥ := fun a ha => by
    rw [CoreArithmeticNs2216.convex_measure_eq_lem_2754, core_arithmetic_eq_lem_15176.high a (by linarith)]; exact CoreArithmeticNs2216.matrix_le_lem_152 S.res
  have core_arithmetic_le_lem_4728 := integrable_le_lem hanti hfr low high (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) (S.zmodZmodDef x))
    (by simp only [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
  have core_arithmetic_le_lem_2850 := integrable_le_lem hanti hfr low high (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator T) (S.zmodZmodDef z))
    (by simp only [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
  rw [convex_measure_eq_lem_500 (S.zmodZmodDef x), convex_measure_eq_lem_500 (S.zmodZmodDef z), FilteredRingGrading.convex_measure_lt_lem_368 (S.zmodZmodDef v) (S.zmodZmodDef x),
    FilteredRingGrading.convex_measure_lt_lem_368 (S.zmodZmodDef v) (S.zmodZmodDef z), FilteredRingGrading.integral_le_of_integrable_lem_6 core_arithmetic_le_lem_4728, FilteredRingGrading.integral_le_of_integrable_lem_6 core_arithmetic_le_lem_2850,
    ← integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
  congr 1
  funext a
  simp only [CoreArithmeticNs2216.convex_measure_eq_lem_2754, FilteredRingGrading.convex_measure_eq_lem_2104, h_step_hyp_62116, h_norm_le_hyp_160, hxz]
  split_ifs <;> ring

theorem artin_galois_le_lem_2976 {cp : ArtinGaloisStruct10 h.toExt} (S : ConvexMeasureIncNs h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : FilteredRingGrading.ConvexMeasureNs78 w R) (hxz : x.integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.nu_2 (FilteredRingGrading.propIndicator (w.step a))) ≤ S.b z (S.nu_2 (FilteredRingGrading.propIndicator (w.step a))) + c) :
    tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef w) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef z) (S.zmodZmodDef w) + 2 * R * c := by
  have h_abs_hyp_162 : mass_2 (S.R.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact S.res.val_fld_6486
  have hmM : mass_2 (h.W.M.Sub Unit) = 1 := S.norm_iff_lem.convex_measure_eq_lem_1214
  have h_step_hyp_62116 : (S.zmodZmodDef x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := (S.res.convex_measure_eq_lem_1674 x).1
  have h_norm_le_hyp_160 : (S.zmodZmodDef z).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := (S.res.convex_measure_eq_lem_1674 z).1
  have hχ : ∀ a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red (w.step a))) (S.zmodZmodDef x) -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red (w.step a))) (S.zmodZmodDef z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.witt_subspace_eq_lem_2762, FilteredRingGrading.convex_measure_eq_lem_2104, FilteredRingGrading.convex_measure_eq_lem_2104, h_step_hyp_62116, h_norm_le_hyp_160, hxz, sub_self]; exact hc
    · rw [hb, CoreArithmeticNs2216.matrix_le_lem_152, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578, sub_self]; exact hc
    have e1 := ConvexMeasureIncNs.convex_measure_eq_lem_4052 S.res x (w.step a)
    have e2 := ConvexMeasureIncNs.convex_measure_eq_lem_4052 S.res z (w.step a)
    change S.core_arithmetic_eq_lem_17920.norm_iff_lem.b x (S.core_arithmetic_eq_lem_17920.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator (w.step a))) ≤
      S.core_arithmetic_eq_lem_17920.norm_iff_lem.b z (S.core_arithmetic_eq_lem_17920.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator (w.step a))) + c at s
    rw [e1, e2, FilteredRingGrading.convex_measure_eq_lem_3122 h_abs_hyp_162, FilteredRingGrading.convex_measure_eq_lem_3122 h_abs_hyp_162] at s
    change tensorLiouvilleDef_126 (S.zmodZmodDef x) _ - (S.zmodZmodDef x).integrable_integral_eq_of_tendsto_lem * _ ≤ tensorLiouvilleDef_126 (S.zmodZmodDef z) _ - (S.zmodZmodDef z).integrable_integral_eq_of_tendsto_lem * _ + c at s
    rw [h_step_hyp_62116, h_norm_le_hyp_160, hxz, convex_measure_eq_lem_500 (S.zmodZmodDef x), convex_measure_eq_lem_500 (S.zmodZmodDef z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := convex_measure_eq_zero_lem_728 x; have := convex_measure_eq_zero_lem_728 z; positivity
  set δ : ℝ := ε / K with h_step_hyp_59250
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.convex_measure_prop_lem δ 0 hδ with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : FilteredRingGrading.ConvexMeasureNs78 v (R + δ) := hw.convex_measure_prop_lem hδ
  have hfin : (range v.step).Finite := hw.convex_measure_finite_lem_6 hδ
  have core_arithmetic_exists_lem_630 : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := integral_eq_lem_410 S hxz core_arithmetic_eq_lem_15176 hfin
  have J := FilteredRingGrading.ConvexMeasureNs78.integral_le_lem_36 core_arithmetic_eq_lem_15176 (by positivity) hfin
    (fun T => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red T)) (S.zmodZmodDef x) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.res.red T)) (S.zmodZmodDef z))
    (by simp only [CoreArithmeticNs2216.matrix_le_lem_152, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, sub_self])
    (by simp only [S.res.witt_subspace_eq_lem_2762, FilteredRingGrading.convex_measure_eq_lem_2104, h_step_hyp_62116, h_norm_le_hyp_160, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := core_arithmetic_exists_lem_630 a; rw [hb]; exact hχ b)
  have hd : dist (S.zmodZmodDef w) (S.zmodZmodDef v) ≤ δ := by
    refine (S.res.core_arithmetic_le_of_prime_lem_46 w v).trans ?_
    have := FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_3330 hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := AnalyticZeroFree.convex_measure_le_lem_66 (S.zmodZmodDef w) (S.zmodZmodDef v) (S.zmodZmodDef x)
  have sqrtNormIntegralDef := AnalyticZeroFree.convex_measure_le_lem_66 (S.zmodZmodDef v) (S.zmodZmodDef w) (S.zmodZmodDef z)
  rw [dist_comm] at sqrtNormIntegralDef
  rw [(S.res.convex_measure_eq_lem_1674 x).2] at l1
  rw [(S.res.convex_measure_eq_lem_1674 z).2] at sqrtNormIntegralDef
  rw [convex_measure_eq_lem_500 (S.zmodZmodDef x) (S.zmodZmodDef w), convex_measure_eq_lem_500 (S.zmodZmodDef z) (S.zmodZmodDef w)]
  rw [convex_measure_eq_lem_500 (S.zmodZmodDef x) (S.zmodZmodDef v), convex_measure_eq_lem_500 (S.zmodZmodDef z) (S.zmodZmodDef v)] at I
  have hx0 := convex_measure_eq_zero_lem_728 x
  have h_step_hyp_21172 := convex_measure_eq_zero_lem_728 z
  have m1 : dist (S.zmodZmodDef w) (S.zmodZmodDef v) * norm_integral_eq_of_measurable_lem x ≤ δ * norm_integral_eq_of_measurable_lem x := mul_le_mul_of_nonneg_right hd hx0
  have log_sum_prod_exists_lem : dist (S.zmodZmodDef w) (S.zmodZmodDef v) * norm_integral_eq_of_measurable_lem z ≤ δ * norm_integral_eq_of_measurable_lem z := mul_le_mul_of_nonneg_right hd h_step_hyp_21172
  have h_log_abs_hyp_18 : δ * K = ε := by rw [h_step_hyp_59250]; field_simp
  have : δ * norm_integral_eq_of_measurable_lem x + δ * norm_integral_eq_of_measurable_lem z + 2 * δ * c ≤ ε := by
    rw [← h_log_abs_hyp_18, hK]; nlinarith
  nlinarith [I, J]

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisConeNs2
