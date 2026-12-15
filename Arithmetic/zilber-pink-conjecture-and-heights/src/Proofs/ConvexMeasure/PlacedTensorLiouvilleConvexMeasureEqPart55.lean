module
public import Proofs.MatrixLinear.ConvexMeasureNs262BlocksMatrixLe220Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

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
    ConvexMeasureRingNs fun b => matrixDef_148 v fun i => (y i).step (b - β i) := by
  simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_412] using
    FilteredRingGrading.convex_measure_eq_of_mono_sum_lem (matrix_mono_eq_lem_2 (M := M) v) (matrix_eq_lem_1822 core_arithmetic_eq_lem_15176) (matrix_exists_lem_60 v)
    (fun U V h => sum_le_of_matrix_lem_12 v U V h) fun i => (y i).convex_measure_eq_lem_126 (β i)

def convexMeasureDef_744 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) : FilteredRingGrading (M.Sub ρ) :=
  FilteredRingGrading.convexMeasureDef_16 (fun b => matrixDef_148 v fun i => (y i).step (b - β i)) (convex_measure_eq_lem_6104 core_arithmetic_eq_lem_15176 y β)

theorem convex_measure_eq_lem_560 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b = matrixDef_148 v fun i => (y i).step (b - β i) := rfl

theorem convex_measure_iff_lem_94 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b ≤ S ↔ ∀ i, CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [convex_measure_eq_lem_560]
  exact ⟨fun h i => (matrix_linear_le_of_matrix_lem_66 v _ i).trans h, matrix_linear_le_of_matrix_lem_6⟩

omit [DecidableEq ρ] in
theorem card_lt_lem_30 (hm : M.mass_2 = 1) : mass_2 (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : matrixDef_148 (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    matrix_linear_eq_of_matrix_lem_1136 fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change ConvexMeasureNs826.matrixLinearDef_900 (⊤ : M.Sub ρ) = _
  rw [← top, matrix_sum_eq_lem_162, show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem convex_measure_lt_lem_248 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) :
    IsMatrixCardMatrixLtPred v y β = fun b => val ((convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b) - if b < 0 then mass_2 (M.Sub ρ) else 0 := by
  funext b
  rw [IsMatrixCardMatrixLtPred, convex_measure_eq_lem_560, card_lt_lem_30 hm]
  rfl

theorem convex_measure_eq_lem_732 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v y β = (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).integrable_integral_eq_of_tendsto_lem := by
  rw [diff_matrix_det_eq_lem, FilteredRingGrading.integral_le_lem_112, convex_measure_lt_lem_248 hm core_arithmetic_eq_lem_15176]

theorem convex_measure_eq_lem_3356 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    convexMeasureDef_744 core_arithmetic_eq_lem_15176 y (fun i => β i + c) = (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).convex_measure_eq_lem_126 c := by
  refine FilteredRingGrading.ext (funext fun b => ?_)
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, convex_measure_eq_lem_560, convex_measure_eq_lem_560]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem convex_measure_eq_lem_3904 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β := by
  refine FilteredRingGrading.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_560, FilteredRingGrading.convex_measure_ne_zero_lem_168, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact matrix_eq_lem_1822 (M := M) core_arithmetic_eq_lem_15176
    · exact matrix_exists_lem_60 (M := M) v
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hξ, convex_measure_eq_lem_560, convex_measure_eq_lem_560]
    congr 1
    funext i
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    congr 1
    field_simp

theorem convex_measure_le_lem_1486 (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y fun i => s * β i + t * β' i).step c ≤
      (s • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β ⊞₂ t • convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β').step c := by
  rw [FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun c' hc' =>
    ((convexMeasureDef_744 core_arithmetic_eq_lem_15176 y _).anti (le_of_lt hc')).trans ((convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : K)) ((y i).step w) ≤ (convexMeasureDef_744 core_arithmetic_eq_lem_15176 y γ).step b :=
    fun γ b e => e ▸ (convex_measure_iff_lem_94 core_arithmetic_eq_lem_15176).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end PlacedTensorLiouville
