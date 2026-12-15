module

public import Proofs.MatrixLinear.ConvexMeasureNs262BlocksMatrixLe220
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs262
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem convex_measure_eq_lem_6104 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) :
    ConvexMeasureRingNs fun b => matrixDef_148 v fun i => (y i).step (b - β i) :=
  FilteredRingGrading.convex_measure_eq_of_mono_sum_lem (matrix_mono_eq_lem_2 v) (matrix_eq_lem_1822 core_arithmetic_eq_lem_15176) (matrix_exists_lem_60 v) (sum_le_of_matrix_lem_12 v)
    fun i => (y i).convex_measure_eq_lem_126 (β i)

def convexMeasureDef_744 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) : FilteredRingGrading (M.Sub ρ) :=
  FilteredRingGrading.convexMeasureDef_16 (fun b => matrixDef_148 v fun i => (y i).step (b - β i)) (convex_measure_eq_lem_6104 core_arithmetic_eq_lem_15176 y β)

theorem convex_measure_eq_lem_560 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b = matrixDef_148 v fun i => (y i).step (b - β i) := rfl

theorem convex_measure_iff_lem_94 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b ≤ S ↔ ∀ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem card_lt_lem_30 (hm : M.mass_2 = 1) : mass_2 (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact ConvexMeasureNs826.card_eq_lem_38

theorem convex_measure_lt_lem_248 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) :
    IsMatrixCardMatrixLtPred v y β = fun b => val ((convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b) - if b < 0 then mass_2 (M.Sub ρ) else 0 := by
  rw [card_lt_lem_30 hm]
  rfl

theorem convex_measure_eq_lem_732 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v y β = (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).integrable_integral_eq_of_tendsto_lem := by
  rw [diff_matrix_det_eq_lem, convex_measure_lt_lem_248 hm core_arithmetic_eq_lem_15176, FilteredRingGrading.integral_le_lem_112]

theorem convex_measure_eq_lem_3356 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    convexMeasureDef_744 core_arithmetic_eq_lem_15176 y (fun i => β i + c) = (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).convex_measure_eq_lem_126 c := by
  ext1
  funext b
  simp only [convex_measure_eq_lem_560, FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_sub, add_comm c]

theorem convex_measure_eq_lem_3904 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [convex_measure_eq_lem_560, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, NNReal.coe_zero, zero_mul, sub_zero, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    exacts [matrix_eq_lem_1822 core_arithmetic_eq_lem_15176, matrix_exists_lem_60 v]
  · simp only [convex_measure_eq_lem_560, FilteredRingGrading.convex_measure_eq_lem_7182 h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem convex_measure_le_lem_1486 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y fun i => s * β i + t * β' i).step c ≤
      (s • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β ⊞₂ t • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun c' hc' => (convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176 (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht]
    refine le_trans (CoreArithmeticNs170.Sub.abs_le_lem_1920 _ ((y i).anti ?_)) ((convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end PlacedTensorLiouville
