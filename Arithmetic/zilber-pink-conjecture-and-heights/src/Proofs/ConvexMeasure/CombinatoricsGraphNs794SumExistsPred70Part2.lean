module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZeroPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def IsSumExistsPred70 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem convex_measure_eq_lem_3278 (c : ℝ) (s : Set ℝ) : IsSumExistsPred70 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [IsSumExistsPred70, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (IsSumExistsPred70 c) :=
  ⟨by simp only [convex_measure_eq_lem_3278, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem convex_measure_le_lem_1716 (c a : ℝ) :
    (IsSumExistsPred70 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, convex_measure_eq_lem_3278, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def det_eq_lem_278 (S : L) : FilteredRingGrading L := (propIndicator S).convex_measure_eq_lem_126 (-(1 / 2))

theorem convex_measure_le_lem_3114 (S : L) (a : ℝ) : (det_eq_lem_278 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [det_eq_lem_278, convex_measure_eq_zero_lem_412, convex_measure_le_lem_1502]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem convex_measure_prop_lem_388 (S : L) : ConvexMeasureNs78 (det_eq_lem_278 S) (1 / 2) :=
  ⟨fun a ha => by rw [convex_measure_le_lem_3114, ite_eq_left ha],
    fun a ha => by rw [convex_measure_le_lem_3114, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem convex_measure_eq_lem_600 (z : FilteredRingGrading L) (S : L) : tensorLiouvilleDef_126 z (det_eq_lem_278 S) = tensorLiouvilleDef_126 z (propIndicator S) - z.integrable_integral_eq_of_tendsto_lem / 2 := by
  rw [det_eq_lem_278, convex_measure_eq_lem_5708]; ring

theorem convex_measure_prop_lem_348 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    ConvexMeasureShiftNs2 (det_eq_lem_278 S) (det_eq_lem_278 T) U := by
  show tensorLiouvilleDef_126 (propIndicator U) (det_eq_lem_278 S) + tensorLiouvilleDef_126 (propIndicator U) (det_eq_lem_278 T) = 0
  rw [convex_measure_eq_lem_600, convex_measure_eq_lem_600, convex_measure_eq_lem_1918, convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, hS, hT]; ring

variable (hm : mass_2 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem convex_measure_eq_zero_lem_924 : (det_eq_lem_278 S).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [det_eq_lem_278, convex_measure_eq_zero_lem_802, convex_measure_eq_lem_3758, hS, hm]; norm_num

theorem convex_measure_eq_lem_3038 (hT : val T = 1 / 2) : tensorLiouvilleDef_126 (det_eq_lem_278 S) (det_eq_lem_278 T) = val (S ⊓ T) - 1 / 4 := by
  rw [convex_measure_eq_lem_600, convex_measure_eq_zero_lem_924 hm hS, det_eq_lem_278, convex_measure_eq_lem_1172, convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, hT]; ring

theorem convex_measure_eq_lem_7006 : norm_integral_eq_of_measurable_lem (det_eq_lem_278 S) = 1 / 2 := by
  have h := convex_measure_eq_lem_3038 hm hS hS
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (det_eq_lem_278 S) := dist_nonneg
  rw [convex_measure_eq_zero_lem_266, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem convex_measure_eq_lem_5568 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : ConvexMeasureShiftNs (det_eq_lem_278 S) (det_eq_lem_278 T) := by
  show det_eq_lem_278 S ⊞₂ det_eq_lem_278 T = 0
  refine convex_measure_eq_zero_lem_138 (by rw [convex_measure_eq_lem_7006 hm hT, convex_measure_eq_lem_7006 hm hS]) ?_
  rw [convex_measure_eq_lem_3038 hm hS hT, h, CoreArithmeticExtendNs4.val_bot, convex_measure_eq_lem_7006 hm hS]; norm_num

theorem convex_measure_eq_zero_lem_174 : (det_eq_lem_278 S).schemes_curves_eq_lem_2 = IsSumExistsPred70 (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, convex_measure_eq_lem_1800, convex_measure_le_lem_1716, convex_measure_le_lem_3114]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, CoreArithmeticExtendNs4.val_bot]

omit hm hS

theorem convex_measure_eq_lem_5712 {x : FilteredRingGrading L} {r : ℝ} (hx : x.schemes_curves_eq_lem_2 = IsSumExistsPred70 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).schemes_curves_eq_lem_2 = IsSumExistsPred70 (c * r) := by
  rw [abs_eq_lem_1474, hx, IsSumExistsPred70, IsSumExistsPred70, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem ConvexMeasureNs78.box {x y : FilteredRingGrading L} {R R' : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R') : ConvexMeasureNs78 (x ⊞₂ y) (R + R') := by
  rw [convex_measure_iff_lem_36] at hx hy ⊢
  have key (s t : ℝ) : (const s : FilteredRingGrading L) ⊞₂ const t = const (s + t) := by
    rw [convex_measure_eq_lem_4738]; ext a; simp only [convex_measure_eq_zero_lem_412, convex_measure_le_lem_3048, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := matrix_linear_subset_lem_60 hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := matrix_linear_subset_lem_60 hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem ConvexMeasureNs78.convex_measure_prop_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) {x : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureNs78 x R) :
    ConvexMeasureNs78 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) R :=
  ⟨fun a ha => by rw [convex_measure_eq_lem_466, hx.low a ha, ht],
    fun a ha => by rw [convex_measure_eq_lem_466, hx.high a ha, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]⟩

theorem convex_measure_eq_lem_734 (x : FilteredRingGrading L) {a b : ℝ} (h : a ≤ b) : x.schemes_curves_eq_lem_2.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800]
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
