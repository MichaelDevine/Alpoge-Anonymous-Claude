module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZero
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart27

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def IsSumExistsPred70 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem convex_measure_eq_lem_3278 (c : ℝ) (s : Set ℝ) : IsSumExistsPred70 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [IsSumExistsPred70, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (IsSumExistsPred70 c) :=
  ⟨by rw [convex_measure_eq_lem_3278, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem convex_measure_le_lem_1716 (c a : ℝ) :
    (IsSumExistsPred70 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, convex_measure_eq_lem_3278]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def det_eq_lem_278 (S : L) : FilteredRingGrading L := (propIndicator S).convex_measure_eq_lem_126 (-(1 / 2))

theorem convex_measure_le_lem_3114 (S : L) (a : ℝ) : (det_eq_lem_278 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [det_eq_lem_278, convex_measure_eq_zero_lem_412, convex_measure_le_lem_1502]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem convex_measure_prop_lem_388 (S : L) : ConvexMeasureNs78 (det_eq_lem_278 S) (1 / 2) where
  low a ha := by rw [convex_measure_le_lem_3114, ite_eq_left ha]
  high a ha := by rw [convex_measure_le_lem_3114, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem convex_measure_eq_lem_600 (z : FilteredRingGrading L) (S : L) : tensorLiouvilleDef_126 z (det_eq_lem_278 S) = tensorLiouvilleDef_126 z (propIndicator S) - z.integrable_integral_eq_of_tendsto_lem / 2 := by
  rw [det_eq_lem_278, convex_measure_eq_lem_5708]; ring

theorem convex_measure_prop_lem_348 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    ConvexMeasureShiftNs2 (det_eq_lem_278 S) (det_eq_lem_278 T) U := by
  rw [ConvexMeasureShiftNs2, convex_measure_eq_lem_600, convex_measure_eq_lem_600, convex_measure_eq_lem_1918, convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, hS, hT]; ring

variable (hm : mass_2 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem convex_measure_eq_zero_lem_924 : (det_eq_lem_278 S).integrable_integral_eq_of_tendsto_lem = 0 := by rw [det_eq_lem_278, convex_measure_eq_zero_lem_802, convex_measure_eq_lem_3758, hm, hS]; ring

theorem convex_measure_eq_lem_3038 (hT : val T = 1 / 2) : tensorLiouvilleDef_126 (det_eq_lem_278 S) (det_eq_lem_278 T) = val (S ⊓ T) - 1 / 4 := by
  rw [convex_measure_eq_lem_600, convex_measure_eq_zero_lem_924 hm hS, convex_measure_eq_lem_500, convex_measure_eq_lem_600, convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, hT, inf_comm]; ring

theorem convex_measure_eq_lem_7006 : norm_integral_eq_of_measurable_lem (det_eq_lem_278 S) = 1 / 2 := by
  refine (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (by norm_num)).1 ?_
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3038 hm hS hS, inf_idem, hS]; norm_num

theorem convex_measure_eq_lem_5568 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : ConvexMeasureShiftNs (det_eq_lem_278 S) (det_eq_lem_278 T) :=
  convex_measure_eq_zero_lem_138 (by rw [convex_measure_eq_lem_7006 hm hS, convex_measure_eq_lem_7006 hm hT])
    (by rw [convex_measure_eq_lem_3038 hm hS hT, h, CoreArithmeticExtendNs4.val_bot, convex_measure_eq_lem_7006 hm hS]; norm_num)

theorem convex_measure_eq_zero_lem_174 : (det_eq_lem_278 S).schemes_curves_eq_lem_2 = IsSumExistsPred70 (1 / 2) :=
  convex_measure_eq_lem_4284 _ fun a => by
    rw [convex_measure_le_lem_1716, convex_measure_le_lem_3114]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← mass_2, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, CoreArithmeticExtendNs4.val_bot] <;> norm_num

omit hm hS

theorem convex_measure_eq_lem_5712 {x : FilteredRingGrading L} {r : ℝ} (hx : x.schemes_curves_eq_lem_2 = IsSumExistsPred70 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).schemes_curves_eq_lem_2 = IsSumExistsPred70 (c * r) :=
  convex_measure_eq_lem_4284 _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [convex_measure_eq_lem_7182 hc, ← convex_measure_eq_lem_1800, hx, convex_measure_le_lem_1716, div_le_iff₀' pos, mul_neg]

theorem ConvexMeasureNs78.box {x y : FilteredRingGrading L} {R R' : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R') : ConvexMeasureNs78 (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using convex_measure_le_lem_2472 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (convex_measure_le_lem_646 (z := const (R + R')) (fun b c => ?_) a).trans (convex_measure_le_lem_886 ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [convex_measure_lt_lem_302 (by linarith)]
    exact le_top

theorem ConvexMeasureNs78.convex_measure_prop_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) {x : FilteredRingGrading L} {R : ℝ} (hx : ConvexMeasureNs78 x R) :
    ConvexMeasureNs78 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) R where
  low a ha := by rw [convex_measure_eq_lem_466, hx.low a ha, ht]
  high a ha := by rw [convex_measure_eq_lem_466, hx.high a ha, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]

theorem convex_measure_eq_lem_734 (x : FilteredRingGrading L) {a b : ℝ} (h : a ≤ b) : x.schemes_curves_eq_lem_2.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800]
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
