module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026.ConvexMeasureNs1074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsConvexMeasureLePred64 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem mono_iff_lem_8 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ IsConvexMeasureLePred64 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [IsConvexMeasureLePred64, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem mono_abs_le_lem_24 (hδ : 0 < δ) : Monotone (IsConvexMeasureLePred64 δ θ R) := fun a b h => by
  unfold IsConvexMeasureLePred64
  gcongr

theorem abs_le_lem_118 (a : ℝ) : |IsConvexMeasureLePred64 δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [IsConvexMeasureLePred64]
  exact_mod_cast this

theorem core_arithmetic_lt_lem_200 (hδ : 0 < δ) : FilteredRingGrading.ConvexMeasureNs412 (IsConvexMeasureLePred64 δ θ R) :=
  ⟨mono_abs_le_lem_24 hδ, R, fun a => (abs_le_lem_118 a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem core_arithmetic_lt_lem_336 (hδ : 0 < δ) : FilteredRingGrading.ConvexMeasureNs412 fun a => -IsConvexMeasureLePred64 δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (mono_abs_le_lem_24 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (abs_le_lem_118 _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem core_arithmetic_eq_lem_16366 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    FilteredRingGrading.comp (IsConvexMeasureLePred64 δ θ R) (core_arithmetic_lt_lem_200 hδ) n = convex_measure_eq_lem_3002 R ((δ⁻¹ • n).convex_measure_eq_lem_126 θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ IsConvexMeasureLePred64 δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ IsConvexMeasureLePred64 δ θ R b := fun b => by
    rw [IsConvexMeasureLePred64, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [FilteredRingGrading.abs_le_lem_2240, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, mono_iff_lem_8 hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem core_arithmetic_prop_lem_2438 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (FilteredRingGrading.comp _ (core_arithmetic_lt_lem_336 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -IsConvexMeasureLePred64 δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -IsConvexMeasureLePred64 δ θ R (-b) ↔ ¬ m ≤ IsConvexMeasureLePred64 δ θ R (-b) := by
      rw [IsConvexMeasureLePred64]
      norm_cast
      omega
    rw [lt, mono_iff_lem_8 hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [FilteredRingGrading.abs_le_lem_2240, Set.mem_ofPred_eq, cut]

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville
