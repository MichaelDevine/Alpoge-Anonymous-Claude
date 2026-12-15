module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part4
import Proofs.ConvexMeasure.ConvexMeasureNs186IccConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open CoreArithmeticNs3666
theorem convex_measure_le_lem_316 (x : FilteredRingGrading L) (S T : L) :
    tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator T) x ≤ tensorLiouvilleDef_126 (propIndicator (S ⊔ T)) x + tensorLiouvilleDef_126 (propIndicator (S ⊓ T)) x :=
  ConvexMeasureNs186.convex_measure_le_lem_316 x S T
theorem convex_measure_lt_lem_368 (z x : FilteredRingGrading L) : tensorLiouvilleDef_126 z x = integralDef_30 (fun S => tensorLiouvilleDef_126 (propIndicator S) x) z :=
  ConvexMeasureNs186.convex_measure_lt_lem_368 z x
theorem convex_measure_eq_lem_2104 (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator ⊤) x = x.integrable_integral_eq_of_tendsto_lem := ConvexMeasureNs186.convex_measure_eq_lem_2104 x
theorem abs_le_lem_810 (S T : L) (x : FilteredRingGrading L) :
    |tensorLiouvilleDef_126 (propIndicator S) x - tensorLiouvilleDef_126 (propIndicator T) x| ≤ norm_integral_eq_of_measurable_lem x * √(ConvexMeasureNs2062.convexMeasureDef_34 S T) :=
  ConvexMeasureNs186.abs_le_lem_810 S T x
theorem convex_measure_le_lem_376 (S : L) {x y : FilteredRingGrading L} (h : x ≤ y) : tensorLiouvilleDef_126 (propIndicator S) x ≤ tensorLiouvilleDef_126 (propIndicator S) y :=
  ConvexMeasureNs186.convex_measure_le_lem_376 S h
theorem convex_measure_le_lem_610 {x y : FilteredRingGrading L} (h : x ≤ y) : x.integrable_integral_eq_of_tendsto_lem ≤ y.integrable_integral_eq_of_tendsto_lem := by
  rw [← convex_measure_eq_lem_2104, ← convex_measure_eq_lem_2104]
  exact convex_measure_le_lem_376 ⊤ h
theorem convex_measure_le_lem_930 {x y : FilteredRingGrading L} (h : x ≤ y) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y :=
  ConvexMeasureNs186.convex_measure_le_lem_930 h hm
theorem convex_measure_le_lem_1700 (x : FilteredRingGrading L) (a : ℝ) (S : L) :
    tensorLiouvilleDef_126 (propIndicator S) x - a * val S ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ∧
    (tensorLiouvilleDef_126 (propIndicator (x.step a)) x - a * val (x.step a) ≤ tensorLiouvilleDef_126 (propIndicator S) x - a * val S → S ≤ x.step a) :=
  ConvexMeasureNs186.convex_measure_le_lem_1700 x a S

theorem ConvexMeasureShiftNs.symm {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs x' x :=
  show x' ⊞₂ x = 0 from (convex_measure_eq_lem_5090 x' x).trans h
theorem ConvexMeasureShiftNs.smul {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (a : ℝ≥0) : ConvexMeasureShiftNs (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from convex_measure_eq_zero_lem_706 h a
theorem ConvexMeasureShiftNs.schemes_curves_eq_lem_2 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') : x'.schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map Neg.neg :=
  ConvexMeasureNs186.convex_measure_eq_lem_7664 h
theorem ConvexMeasureShiftNs.integrable_integral_eq_of_tendsto_lem {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') : x'.integrable_integral_eq_of_tendsto_lem = -x.integrable_integral_eq_of_tendsto_lem := ConvexMeasureNs186.convex_measure_eq_lem_1580 h
theorem ConvexMeasureShiftNs.convex_measure_prop_lem_14 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := ConvexMeasureNs186.convex_measure_eq_lem_2380 h ha
theorem ConvexMeasureShiftNs.convex_measure_mem_lem_280 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := ConvexMeasureNs186.convex_measure_lt_lem_62 h a
theorem convex_measure_prop_lem_1336 {x x' : FilteredRingGrading L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : ConvexMeasureShiftNs x x' := ConvexMeasureNs186.convex_measure_prop_lem_1336 hD h
theorem ConvexMeasureShiftNs.comp {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ)
    (hφ' : ConvexMeasureNs412 fun a => -φ (-a)) :
    ConvexMeasureShiftNs (comp φ hφ x) (comp _ hφ' x') := ConvexMeasureNs186.convex_measure_prop_lem_830 h φ hφ hφ'
theorem ConvexMeasureShiftNs.convex_measure_iff_lem_230 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (z : FilteredRingGrading L) : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' ≤ 0 :=
  convex_measure_le_lem_3018 h z
theorem ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (z : FilteredRingGrading L) :
    WittSubspacePointsNs4 x x' z ↔ tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' = 0 :=
  ConvexMeasureNs186.polynomial_rings_iff_lem_330 h z
theorem ConvexMeasureShiftNs.convex_measure_iff_lem_44 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') {z : FilteredRingGrading L} : WittSubspacePointsNs4 x x' z ↔ ConvexMeasureNs1122 x x' z :=
  h.polynomial_rings_iff_lem_330 z
theorem ConvexMeasureShiftNs.convex_measure_iff_lem_22 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (S : L) : ConvexMeasureShiftNs2 x x' S ↔
    ∀ a, x.schemes_curves_eq_lem_2 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := ConvexMeasureNs186.convex_measure_iff_lem_22 h S
theorem ConvexMeasureShiftNs2.symm {x x' : FilteredRingGrading L} {S : L} (h : ConvexMeasureShiftNs2 x x' S) : ConvexMeasureShiftNs2 x' x S :=
  show tensorLiouvilleDef_126 (propIndicator S) x' + tensorLiouvilleDef_126 (propIndicator S) x = 0 from (add_comm _ _).trans h
theorem WittSubspacePointsNs4.symm {x x' z : FilteredRingGrading L} (h : WittSubspacePointsNs4 x x' z) : WittSubspacePointsNs4 x' x z := fun a => (h a).symm
theorem ConvexMeasureShiftNs.abs_subset_lem_22 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs2 x x' ⊥ ∧ ConvexMeasureShiftNs2 x x' ⊤ ∧
    SupClosed {S | ConvexMeasureShiftNs2 x x' S} ∧ InfClosed {S | ConvexMeasureShiftNs2 x x' S} ∧
    ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {S | ConvexMeasureShiftNs2 x x' S} ⊆ {S | ConvexMeasureShiftNs2 x x' S} := ConvexMeasureNs186.abs_subset_lem_22 h
theorem ConvexMeasureShiftNs.convex_measure_prop_lem_1284 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ)
    (hφ' : ConvexMeasureNs412 fun a => -φ (-a)) {S : L} (hS : ConvexMeasureShiftNs2 x x' S) :
    ConvexMeasureShiftNs2 (FilteredRingGrading.comp φ hφ x) (FilteredRingGrading.comp _ hφ' x') S :=
  ConvexMeasureNs186.convex_measure_prop_lem_1284 h φ hφ hφ' hS
section Shift
variable {n n' x y z : FilteredRingGrading L} (h : ConvexMeasureShiftNs n n')
include h
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_3640 : WittSubspacePointsNs4 n n' n := h.convex_measure_iff_lem_44.2 (convex_measure_eq_lem_1828 h)
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_1652 : WittSubspacePointsNs4 n n' n' := h.convex_measure_iff_lem_44.2 (convex_measure_eq_lem_1828 h.symm).symm
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_7012 (c : ℝ) : WittSubspacePointsNs4 n n' (const c) := by
  refine (h.polynomial_rings_iff_lem_330 _).2 ?_
  rw [convex_measure_eq_lem_1096, convex_measure_eq_lem_1096, h.integrable_integral_eq_of_tendsto_lem]
  ring
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_3316 (hx : WittSubspacePointsNs4 n n' x) (a : ℝ≥0) : WittSubspacePointsNs4 n n' (a • x) :=
  h.convex_measure_iff_lem_44.2 ((h.convex_measure_iff_lem_44.1 hx).smul a)
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_6714 (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) : WittSubspacePointsNs4 n n' (x ⊞₂ y) :=
  h.convex_measure_iff_lem_44.2 ((h.convex_measure_iff_lem_44.1 hx).box h (h.convex_measure_iff_lem_44.1 hy))
theorem ConvexMeasureShiftNs.abs_eq_lem_1020 : CoreArithmeticNs176.ConvexMeasureNs650 {z | WittSubspacePointsNs4 n n' z} := by
  rw [show {z | WittSubspacePointsNs4 n n' z} = {z | ConvexMeasureNs1122 n n' z} from Set.ext fun _ => h.convex_measure_iff_lem_44]
  exact abs_eq_zero_lem_22 h
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_2440 (hx : WittSubspacePointsNs4 n n' x) (a : ℝ≥0) : WittSubspacePointsNs4 (a • n) (a • n') x :=
  (h.smul a).convex_measure_iff_lem_44.2 ((h.convex_measure_iff_lem_44.1 hx).abs_eq_lem_10 a)
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_4070 (hx : WittSubspacePointsNs4 n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.convex_measure_iff_lem_44.1 hx).witt_subspace_prop_lem_2 h
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_5946 (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) : tensorLiouvilleDef_126 n (x ⊞₂ y) = tensorLiouvilleDef_126 n x + tensorLiouvilleDef_126 n y :=
  (h.convex_measure_iff_lem_44.1 hx).convex_measure_eq_lem_5946 h (h.convex_measure_iff_lem_44.1 hy)
theorem ConvexMeasureShiftNs.convex_measure_le_lem_3684 (hx : WittSubspacePointsNs4 n n' x) (hz : WittSubspacePointsNs4 n n' z) : tensorLiouvilleDef_126 z (x ⊞₂ n) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z n :=
  (h.convex_measure_iff_lem_44.1 hx).convex_measure_le_lem_3684 h (h.convex_measure_iff_lem_44.1 hz)
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_7224 (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.convex_measure_iff_lem_44.1 hx).convex_measure_eq_lem_7224 h (h.convex_measure_iff_lem_44.1 hy)
theorem ConvexMeasureShiftNs.convex_measure_eq_lem_1594 (hx : WittSubspacePointsNs4 n n' x) (hy : WittSubspacePointsNs4 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.convex_measure_iff_lem_44.1 hx).convex_measure_eq_lem_18 h (h.convex_measure_iff_lem_44.1 hy)
end Shift
theorem ConvexMeasureShiftNs.witt_subspace_prop_lem_2 {x x' z z' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x') (hz : WittSubspacePointsNs4 x x' z) (hz' : WittSubspacePointsNs4 x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.convex_measure_eq_lem_4070 hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.convex_measure_eq_lem_4070 hz'

section h_step_hyp_35464
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem convex_measure_le_lem_168 (x y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ∧ norm_integral_eq_of_measurable_lem (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = norm_integral_eq_of_measurable_lem x :=
  ConvexMeasureNs186.convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht x y
theorem convex_measure_eq_zero_lem_1044 (t : ℝ≥0) (x : FilteredRingGrading L) : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (t • x) = t • convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x := by
  rw [convex_measure_eq_lem_14, convex_measure_eq_lem_14, convex_measure_eq_lem_1634]
theorem convex_measure_eq_zero_lem_252 : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht 0 = 0 := by
  simp only [convex_measure_eq_lem_136, convex_measure_eq_lem_3900]
theorem convex_measure_eq_lem_5148 : LipschitzWith 1 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht x y
  have hy := (convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [abs_le_lem_16, abs_le_lem_16, hx, hy]
  linarith
theorem convex_measure_eq_lem_2630 {x y : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 x y) :
    dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = dist x y := by
  have hx := (convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht x y).2
  have hy := (convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [abs_le_lem_16, abs_le_lem_16, hx, hy, h]
theorem convex_measure_eq_lem_4706 {x y : FilteredRingGrading L}
    (h : dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = dist x y) :
    convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (x ⊞₂ y) = convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y :=
  convex_measure_eq_lem_1658 (convex_measure_eq_lem_5148 f core_arithmetic_eq_lem_15176 ht) (convex_measure_eq_zero_lem_1044 f core_arithmetic_eq_lem_15176 ht) h
theorem convex_measure_eq_lem_5756 (x y : FilteredRingGrading L) (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 x y) :
    convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (x ⊞₂ y) = convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y :=
  convex_measure_eq_lem_4706 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_lem_2630 f core_arithmetic_eq_lem_15176 ht h)
theorem convex_measure_eq_lem_1730 {x y : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 x y) :
    complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y :=
  ConvexMeasureNs186.convex_measure_eq_lem_1730 f core_arithmetic_eq_lem_15176 ht h
theorem ConvexMeasureShiftNs.convex_measure_prop_lem_10 {x x' : FilteredRingGrading L} (h : ConvexMeasureShiftNs x x')
    (e : dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x') = dist x x') :
    ConvexMeasureShiftNs (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x') := by
  show FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x' = 0
  rw [← convex_measure_eq_lem_4706 f core_arithmetic_eq_lem_15176 ht e, show x ⊞₂ x' = 0 from h, convex_measure_eq_zero_lem_252]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem convex_measure_eq_lem_2924 : Isometry (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht) :=
  Isometry.of_dist_eq fun x y => convex_measure_eq_lem_2182 f core_arithmetic_eq_lem_15176 ht hi x y
theorem convex_measure_eq_lem_206 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_5552 (convex_measure_eq_lem_2924 f core_arithmetic_eq_lem_15176 ht hi) (convex_measure_eq_zero_lem_252 f core_arithmetic_eq_lem_15176 ht) x y
theorem convex_measure_eq_lem_3946 (x y : FilteredRingGrading L) : complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y :=
  convex_measure_eq_lem_1730 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_lem_206 f core_arithmetic_eq_lem_15176 ht hi x y).le
theorem abs_mem_lem_208 (x y : FilteredRingGrading L) :
    convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (x ⊞₂ y) = convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y :=
  convex_measure_eq_lem_4706 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_lem_2182 f core_arithmetic_eq_lem_15176 ht hi x y)
theorem abs_le_lem_1594 : Set.range (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  ConvexMeasureNs186.abs_le_lem_1594 f core_arithmetic_eq_lem_15176 ht hi
end h_step_hyp_35464
theorem convex_measure_le_lem_1036 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C : ℝ) (core_arithmetic_eq_lem_15176 ht hb) (x y : FilteredRingGrading L) :
    dist (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x) (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb y) ≤ √C * dist x y :=
  ConvexMeasureNs186.convex_measure_le_lem_1036 f C core_arithmetic_eq_lem_15176 ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem convex_measure_le_lem_3776 (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (tensor_liouville_le_lem_2 b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (convex_measure_le_lem_1036 (zmodMatrixDef b a) 1 (convex_measure_le_lem_204 b a) _ _ x y).trans (by simp)
theorem integral_le_lem_54 (b a : L) [Fact (b ≤ a)] (x : FilteredRingGrading L) :
    (tensor_liouville_le_lem_2 b a x).integrable_integral_eq_of_tendsto_lem = tensorLiouvilleDef_126 (propIndicator a) x - tensorLiouvilleDef_126 (propIndicator b) x :=
  ConvexMeasureNs186.integral_le_lem_54 x
theorem integral_le_lem_48 {x y : FilteredRingGrading L} (h : ∀ a, 0 ≤ tensorLiouvilleDef_126 (propIndicator (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.schemes_curves_eq_lem_2 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).schemes_curves_eq_lem_2 :=
  ConvexMeasureNs186.integral_le_lem_48 h c
end FilteredRingGrading

end PlacedTensorLiouville
