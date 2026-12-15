module

public import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasure616
public import Proofs.ConvexMeasure.HeightsSumMem1092
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1968
open CoreArithmeticNs3666 FilteredRingGrading

section Shift
variable {L : Type*} [CoreArithmeticExtendNs4 L] (a : ℝ) (k : ℝ≥0) (y : FilteredRingGrading L)

def shift : ℤ := ⌊(mid a k y).integrable_integral_eq_of_tendsto_lem⌋

def convexMeasureDef_708 : FilteredRingGrading L := (mid a k y).convex_measure_eq_lem_126 (-shift a k y : ℤ)

def convexMeasureDef_682 : FilteredRingGrading L := (IsCombinatoricsGraphLtPred14 a k y).convex_measure_eq_lem_126 (shift a k y)

theorem convex_measure_eq_lem_642 : convexMeasureDef_682 a k y ⊞₂ convexMeasureDef_708 a k y = y := by
  rw [convexMeasureDef_682, convexMeasureDef_708, convex_measure_eq_lem_6664, convex_measure_eq_lem_5090, convex_measure_eq_lem_6664, convex_measure_eq_lem_5090, convex_measure_le_lem_3928, convex_measure_eq_lem_364]
  simp

theorem abs_le_lem_2026 : IsConvexMeasureLePred70 (convexMeasureDef_682 a k y) (convexMeasureDef_708 a k y) :=
  (convex_measure_lt_lem_106.convex_measure_eq_lem_126 _).abs_eq_lem_1500 (convex_measure_lt_lem_204.convex_measure_eq_lem_126 _)

variable (hm : PlacedTensorLiouville.mass_2 L = 1)
include hm

theorem abs_le_lem_1978 : |(convexMeasureDef_708 a k y).integrable_integral_eq_of_tendsto_lem| ≤ 1 := by
  rw [convexMeasureDef_708, convex_measure_eq_zero_lem_802, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).integrable_integral_eq_of_tendsto_lem, Int.lt_floor_add_one (mid a k y).integrable_integral_eq_of_tendsto_lem]

theorem exp_abs_le_of_card_lem : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (CoreArithmeticNs1618.abs_le_lem_38 hm (convex_measure_prop_lem_402 (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).integrable_integral_eq_of_tendsto_lem, Int.lt_floor_add_one (mid a k y).integrable_integral_eq_of_tendsto_lem]

theorem convex_measure_exists_lem_142 : (convexMeasureDef_708 a k y).ConvexMeasureNs78 (2 * k + 1) :=
  (convex_measure_le_of_abs_lem_2 convex_measure_prop_lem_402 (by simpa only [Int.cast_neg, abs_neg] using exp_abs_le_of_card_lem a k y hm)).mono
    (by linarith)

theorem convex_measure_le_lem_1236 {v : FilteredRingGrading L} {r : ℝ} (h : v.ConvexMeasureNs78 r) :
    ∃ w : FilteredRingGrading L, w.ConvexMeasureNs78 (r + (2 * k + 1)) ∧ dist (convexMeasureDef_682 a k y) w ≤ dist y v :=
  ⟨(IsCombinatoricsGraphLtPred14 a k v).convex_measure_eq_lem_126 (shift a k y), (convex_measure_le_of_abs_lem_2 (convex_measure_prop_lem_332 h) (exp_abs_le_of_card_lem a k y hm)).mono (by linarith),
    (convex_measure_eq_lem_4590 _ _ _).trans_le (convex_measure_le_lem_2660 y v)⟩

theorem abs_le_lem_1538 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (convexMeasureDef_708 a k y).matrix_linear_eq_lem_3254 (t • propIndicator (y.step j)).matrix_linear_eq_lem_3254 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have contNormDef : dist (mid a k y) (k • propIndicator (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (convex_measure_le_lem_902 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (propIndicator (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 ((integral_eq_lem_300 _).trans_le ((convex_measure_le_lem_156 _).trans_eq hm))
  have convex_measure_eq_lem_4730 : dist (k • propIndicator (y.step j)) (t • propIndicator (y.step j)) ≤ |(k : ℝ) - t| :=
    (abs_eq_fld k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [convexMeasureDef_708, convex_measure_eq_lem_6644 hm]
  exact (abs_le_lem_1176 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add contNormDef convex_measure_eq_lem_4730))
end Shift

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem convex_measure_iff_lem_76 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem convex_measure_eq_lem_5750 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureNs2026.ConvexMeasureNs836 (mid a k y) k := by
  refine .convex_measure_le_lem_4340 (fun c => ?_) convex_measure_prop_lem_402
  have low := convex_measure_iff_lem_76 c 0
  have high := convex_measure_iff_lem_76 c k
  push_cast at low high
  simp only [convex_measure_le_lem_3384, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem convex_measure_le_lem_4316 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureNs2026.ConvexMeasureNs836 (IsCombinatoricsGraphLtPred14 a k y) (ρ + k) := by
  refine .convex_measure_le_lem_4340 (fun c => ?_) ((convex_measure_prop_lem_332 h.computable_exists_lem_38).mono (by simp))
  simp only [convex_measure_le_lem_720, NNReal.coe_natCast, convex_measure_iff_lem_76, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem convex_measure_le_lem_2008 (hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := exp_abs_le_of_card_lem a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem convex_measure_eq_lem_6002 (hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_708 a k y) (2 * k + 1) :=
  ((convex_measure_eq_lem_5750 a k h).convex_measure_eq_lem_126 _).core_arithmetic_le_lem_78 (by have := convex_measure_le_lem_2008 a k hm y; omega)

theorem convex_measure_prop_lem_1330 (hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_682 a k y) (ρ + (2 * k + 1)) :=
  ((convex_measure_le_lem_4316 a k h).convex_measure_eq_lem_126 _).core_arithmetic_le_lem_78 (by have := convex_measure_le_lem_2008 a k hm y; omega)
end ConvexMeasureNs544

section Heights
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem convex_measure_eq_lem_5136 (h : S.A.ConvexMeasureReductionNs2 y) : S.A.ConvexMeasureReductionNs2 (convexMeasureDef_708 a k y) := h.core_arithmetic_le_of_cont_lem (convex_measure_lt_lem_204.convex_measure_eq_lem_126 _)

theorem convex_measure_eq_lem_7454 (h : S.A.ConvexMeasureReductionNs2 y) : S.A.ConvexMeasureReductionNs2 (convexMeasureDef_682 a k y) := h.core_arithmetic_le_of_cont_lem (convex_measure_lt_lem_106.convex_measure_eq_lem_126 _)

theorem convex_measure_eq_lem_4840 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : S.d.D (convexMeasureDef_682 a k y) + S.d.D (convexMeasureDef_708 a k y) = S.d.D y := by
  have h_eq_hyp_104 := convex_measure_prop_lem_1330 a k (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A) h
  have h_eq_hyp_610 := convex_measure_eq_lem_6002 a k (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A) h
  obtain ⟨convexMeasureDef_462, sum⟩ := ConvexMeasureNs30.sum_mem_lem_1092 h_eq_hyp_104 h_eq_hyp_610 (abs_le_lem_2026 _ _ y) S.d.deg
  rw [← convexMeasureDef_462.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem, ← h_eq_hyp_104.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem,
    ← h_eq_hyp_610.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem, convex_measure_eq_lem_642] at sum
  simp only [ConvexMeasureNs62.D, sum, neg_add]

theorem convex_measure_le_lem_3962 (fin : S.A.ConvexMeasureReductionNs2 y) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (convexMeasureDef_708 a k y) := by
  obtain ⟨j, hj, matrix_linear_mem_of_val_lem_10⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • propIndicator (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.convex_measure_eq_lem_822, ← NNReal.coe_natCast, ← S.d.convex_measure_eq_lem_1554 _ 0, convex_measure_eq_lem_2798]
  rw [← flat, convexMeasureDef_708, CoreArithmeticNs1618.convex_measure_exists_lem_334]
  refine neg_le_neg (integral_mono (S.d.integrable_le_lem_16 (fin.core_arithmetic_le_of_cont_lem convex_measure_lt_lem_204))
    (S.d.integrable_le_lem_16 ((MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (fin.2 _)).smul _)) fun c => ?_)
  simp only [convex_measure_le_lem_3384, abs_le_lem_1780, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine matrix_linear_mem_of_val_lem_10 _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end Heights

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968
