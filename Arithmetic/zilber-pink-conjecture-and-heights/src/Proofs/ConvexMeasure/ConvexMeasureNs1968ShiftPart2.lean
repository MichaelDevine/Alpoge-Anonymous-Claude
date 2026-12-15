module

public import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasure616Part2
public import Proofs.ConvexMeasure.HeightsSumMem1092Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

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
  rw [convexMeasureDef_682, convexMeasureDef_708, convex_measure_eq_lem_6664, convex_measure_eq_lem_5090 (IsCombinatoricsGraphLtPred14 a k y), convex_measure_eq_lem_6664, convex_measure_eq_lem_364,
    convex_measure_eq_lem_5090, convex_measure_le_lem_3928]
  simp

theorem abs_le_lem_2026 : IsConvexMeasureLePred70 (convexMeasureDef_682 a k y) (convexMeasureDef_708 a k y) :=
  (convex_measure_lt_lem_106.convex_measure_eq_lem_126 _).abs_eq_lem_1500 (convex_measure_lt_lem_204.convex_measure_eq_lem_126 _)

variable (hm : PlacedTensorLiouville.mass_2 L = 1)
include hm

theorem abs_le_lem_1978 : |(convexMeasureDef_708 a k y).integrable_integral_eq_of_tendsto_lem| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).integrable_integral_eq_of_tendsto_lem
  have h₁ := Int.lt_floor_add_one (mid a k y).integrable_integral_eq_of_tendsto_lem
  rw [convexMeasureDef_708, convex_measure_eq_zero_lem_802, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem exp_abs_le_of_card_lem : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (CoreArithmeticNs1618.abs_le_lem_38 hm
    (convex_measure_prop_lem_402 (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).integrable_integral_eq_of_tendsto_lem
  have h₁ := Int.lt_floor_add_one (mid a k y).integrable_integral_eq_of_tendsto_lem
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem convex_measure_exists_lem_142 : (convexMeasureDef_708 a k y).ConvexMeasureNs78 (2 * k + 1) := by
  have := convex_measure_le_of_abs_lem_2 (convex_measure_prop_lem_402 (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using exp_abs_le_of_card_lem a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem convex_measure_le_lem_1236 {v : FilteredRingGrading L} {r : ℝ} (h : v.ConvexMeasureNs78 r) :
    ∃ w : FilteredRingGrading L, w.ConvexMeasureNs78 (r + (2 * k + 1)) ∧ dist (convexMeasureDef_682 a k y) w ≤ dist y v := by
  refine ⟨(IsCombinatoricsGraphLtPred14 a k v).convex_measure_eq_lem_126 (shift a k y), ?_, ?_⟩
  · have := convex_measure_le_of_abs_lem_2 (convex_measure_prop_lem_332 (a := a) (k := k) h) (exp_abs_le_of_card_lem a k y hm)
    convert this using 1
    ring
  · rw [convexMeasureDef_682, convex_measure_eq_lem_4590]
    exact convex_measure_le_lem_2660 y v

theorem abs_le_lem_1538 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (convexMeasureDef_708 a k y).matrix_linear_eq_lem_3254 (t • propIndicator (y.step j)).matrix_linear_eq_lem_3254 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (propIndicator (y.step j)).matrix_linear_eq_lem_3254 ≤ 1 := (matrix_linear_le_lem_668 hm _).trans <| by
    nlinarith [integral_eq_lem_300 (y.step j), (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (propIndicator (y.step j)))]
  have sum_ne_zero_of_abs_lem := Real.abs_le_sqrt (convex_measure_le_lem_902 (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at sum_ne_zero_of_abs_lem
  rw [convexMeasureDef_708, convex_measure_eq_lem_6644 hm]
  refine (dist_triangle _ ((k : ℝ≥0) • propIndicator (y.step j)).matrix_linear_eq_lem_3254 _).trans
    (add_le_add ((abs_le_lem_1176 hm _ _).trans sum_ne_zero_of_abs_lem) ?_)
  rw [abs_eq_lem_792, abs_eq_lem_792, CoreArithmeticNs3666.abs_eq_fld]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem convex_measure_eq_lem_5750 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureNs2026.ConvexMeasureNs836 (mid a k y) k := by
  refine ConvexMeasureNs2026.ConvexMeasureNs836.convex_measure_le_lem_4340 (fun c => ?_) (by simpa using convex_measure_prop_lem_402 (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [convex_measure_le_lem_3384, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem convex_measure_le_lem_4316 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureNs2026.ConvexMeasureNs836 (IsCombinatoricsGraphLtPred14 a k y) (ρ + k) := by
  refine ConvexMeasureNs2026.ConvexMeasureNs836.convex_measure_le_lem_4340 (fun c => ?_) (by simpa using convex_measure_prop_lem_332 (a := a) (k := k) h.computable_exists_lem_38)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [convex_measure_le_lem_720, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem convex_measure_eq_lem_6002 (hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_708 a k y) (2 * k + 1) :=
  .convex_measure_le_lem_4340 ((convex_measure_eq_lem_5750 a k h).convex_measure_eq_lem_126 _).1 (by simpa using convex_measure_exists_lem_142 (a : ℝ) (k : ℝ≥0) y hm)

theorem convex_measure_prop_lem_1330 (hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (convexMeasureDef_682 a k y) (ρ + (2 * k + 1)) := by
  refine .convex_measure_le_lem_4340 ((convex_measure_le_lem_4316 a k h).convex_measure_eq_lem_126 _).1 ?_
  rw [convexMeasureDef_682]
  convert convex_measure_le_of_abs_lem_2 (convex_measure_prop_lem_332 (a := a) (k := k) h.computable_exists_lem_38)
    (exp_abs_le_of_card_lem (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end ConvexMeasureNs544

section Heights
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem convex_measure_eq_lem_5136 (h : S.A.ConvexMeasureReductionNs2 y) : S.A.ConvexMeasureReductionNs2 (convexMeasureDef_708 a k y) :=
  (h.core_arithmetic_le_of_cont_lem convex_measure_lt_lem_204).convex_measure_eq_lem_126 _

theorem convex_measure_eq_lem_7454 (h : S.A.ConvexMeasureReductionNs2 y) : S.A.ConvexMeasureReductionNs2 (convexMeasureDef_682 a k y) :=
  (h.core_arithmetic_le_of_cont_lem convex_measure_lt_lem_106).convex_measure_eq_lem_126 _

theorem convex_measure_eq_lem_4840 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    S.d.D (convexMeasureDef_682 a k y) + S.d.D (convexMeasureDef_708 a k y) = S.d.D y := by
  have hr := convex_measure_le_lem_4316 a k h
  have hw := convex_measure_eq_lem_5750 a k h
  obtain ⟨hb, hs⟩ := ConvexMeasureNs30.sum_mem_lem_1092 hr hw (convex_measure_lt_lem_106.abs_eq_lem_1500 convex_measure_lt_lem_204) S.d.deg
  rw [convexMeasureDef_682, convexMeasureDef_708, CoreArithmeticNs1618.convex_measure_exists_lem_334, CoreArithmeticNs1618.convex_measure_exists_lem_334]
  unfold ConvexMeasureNs62.D
  conv_rhs => rw [← convex_measure_le_lem_3928 (a : ℝ) (k : ℝ≥0) y]
  rw [hr.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem, hw.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem,
    hb.sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686 S.d.matrix_log_prime_eq_zero_lem, hs]
  ring

theorem convex_measure_le_lem_3962 (fin : S.A.ConvexMeasureReductionNs2 y) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (convexMeasureDef_708 a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, matrix_linear_mem_of_val_lem_10⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [convexMeasureDef_708, CoreArithmeticNs1618.convex_measure_exists_lem_334, ConvexMeasureNs62.D, (convex_measure_eq_lem_5750 a k h).sum_integral_mem_lem_10 _ S.d.matrix_linear_eq_zero_lem_1686
    S.d.matrix_log_prime_eq_zero_lem, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, convex_measure_le_lem_3384, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum matrix_linear_mem_of_val_lem_10
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, convex_measure_le_lem_3384, show x ≤ 0 by omega, S.d.matrix_log_prime_eq_zero_lem]

end Heights

end PlacedTensorLiouville.Heights.ConvexMeasureNs1968
