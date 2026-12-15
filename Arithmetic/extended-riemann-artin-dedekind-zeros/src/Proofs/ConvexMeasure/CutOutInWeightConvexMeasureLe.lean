module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace CombinatoricsGraphNs682

theorem convex_measure_le_lem_274 {A b μ : ℝ} (h_log_hyp_526 : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le h_log_hyp_526
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem abs_le_lem_2228 {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have h_log_hyp_526 : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem convex_measure_le_lem_3476 (hh : 0 < h) : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity

theorem convex_measure_lt_lem_146 (hr : 1 ≤ r) : (0 : ℝ) < convexMeasureDef_276 β r := by
  have : 0 < convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
  exact_mod_cast this

theorem exp_le_lem_672 (hh : 0 < h) (k : ℤ) : 0 < polynomial_rings_eq_lem_5404 h η k := mul_pos hh (Real.exp_pos _)

theorem convex_measure_le_lem_4310 (hN : CombinatoricsGraphNs h η β r k₀) : 0 ≤ IsNormLtPred4 β r := by
  have := hN.prop_fld_1198
  unfold IsNormLtPred4
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem convex_measure_le_lem_3768 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : convexMeasureDef_574 h β r b₁ (r * b₁) l μ ≤ convexMeasureDef_574 h β r b₂ (r * b₂) l μ := by
  have ha := convex_measure_le_lem_3476 hh
  have hD : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (convex_measure_lt_lem_146 hr)
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := abs_le_lem_2228 (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold convexMeasureDef_574
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (convexMeasureDef_756 h * b₁) μ - 3 * convexMeasureDef_756 h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (convexMeasureDef_756 h * b₂) μ - 3 * convexMeasureDef_756 h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨val_fld_5822, val_fld_6406⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * convexMeasureDef_756 h * (b₂ - b₁)) * (((convexMeasureDef_68 β r : ℝ) / 2 - l) + (convexMeasureDef_68 β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * convexMeasureDef_756 h * (b₂ - b₁) - (T₂ - T₁)) * ((convexMeasureDef_68 β r : ℝ) / 2 - ((convexMeasureDef_68 β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ convexMeasureDef_756 h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem convex_measure_le_lem_3568 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb1 : b ≤ 1) :
    convexMeasureDef_574 h β r b (r * b) l μ ≤ 1 := by
  have ha := convex_measure_le_lem_3476 hh
  have hD : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (convex_measure_lt_lem_146 hr)
  have hT := convex_measure_le_lem_274 (μ := μ) (mul_nonneg ha.le polynomial_rings_eq_lem_496)
  have val_fld_2864 := le_max_left (0 : ℝ) (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ)
  have h_step_hyp_12360 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_step_hyp_14068 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold convexMeasureDef_574
  rw [div_le_one hD, h_step_hyp_12360]
  generalize max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) = T at hT val_fld_2864 ⊢
  have e1 : T * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ T * ((convexMeasureDef_68 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) val_fld_2864
  have e2 : T * ((convexMeasureDef_68 β r : ℝ) / 2) ≤ convexMeasureDef_756 h * b * ((convexMeasureDef_68 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have matrix_linear_eq_lem_9940 : 0 ≤ convexMeasureDef_756 h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have matrix_linear_eq_lem_662 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r * (1 - b) := mul_nonneg (mul_nonneg ha.le h_step_hyp_14068) (by linarith)
  have matrix_linear_eq_lem_8308 : 0 ≤ convexMeasureDef_756 h * r := mul_nonneg ha.le hr0
  have core_arithmetic_eq_lem_18972 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r := mul_nonneg ha.le h_step_hyp_14068
  linarith

theorem convex_measure_le_lem_2030 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) {b : ℝ} (polynomial_rings_eq_lem_496 : 0 ≤ b) :
    0 ≤ convexMeasureDef_574 h β r b (r * b) l μ := by
  have ha := convex_measure_le_lem_3476 hh
  have hD : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (convex_measure_lt_lem_146 hr)
  have hT := convex_measure_le_lem_274 (μ := μ) (mul_nonneg ha.le polynomial_rings_eq_lem_496)
  have val_fld_2864 := le_max_left (0 : ℝ) (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ convexMeasureDef_68 β r := by exact_mod_cast hl
  have h_step_hyp_14068 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold convexMeasureDef_574
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) = T at hT val_fld_2864 ⊢
  have e1 : 0 ≤ T * ((convexMeasureDef_68 β r : ℝ) - l) := mul_nonneg val_fld_2864 (by linarith)
  have e2 : T * ((convexMeasureDef_68 β r : ℝ) / 2) ≤ convexMeasureDef_756 h * b * ((convexMeasureDef_68 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have matrix_linear_eq_lem_9940 : 0 ≤ convexMeasureDef_756 h * r * b := mul_nonneg (mul_nonneg ha.le hr0) polynomial_rings_eq_lem_496
  have matrix_linear_eq_lem_662 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r * b := mul_nonneg (mul_nonneg ha.le h_step_hyp_14068) polynomial_rings_eq_lem_496
  linarith

theorem convex_measure_eq_zero_lem_1128 (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : convexMeasureDef_574 h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (convexMeasureDef_756 h * 0) μ - 3 * convexMeasureDef_756 h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold convexMeasureDef_574
  rw [hm]
  simp

theorem convex_measure_eq_lem_2984 (ω : AbelianHeightsNs136) (l j : ℕ) (k : ℤ) :
    convexMeasureDef_896 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (convexMeasureDef_574 h β r (ω j k) (r * ω j k) l (polynomial_rings_eq_lem_5404 h η k)) := by
  simp only [convexMeasureDef_896, NNReal.coe_mul, NNReal.coe_natCast]

theorem convex_measure_eq_lem_1740 (ω : AbelianHeightsNs136) (l j : ℕ) (k : ℤ) :
    convexMeasureDef_726 h η β r ω l j k = Real.toNNReal (convexMeasureDef_574 h β r (ω j k) (r * ω j k) l (polynomial_rings_eq_lem_5404 h η k)) :=
  convex_measure_eq_lem_2984 ω l j k

theorem convex_measure_le_lem_2694 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (convexMeasureDef_574 h β r x (r * x) l μ) ≤ Real.toNNReal (convexMeasureDef_574 h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (convex_measure_le_lem_3768 hh hr hl μ (by exact_mod_cast hxy))

theorem convex_measure_le_lem_4104 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (convexMeasureDef_574 h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (convex_measure_le_lem_3568 hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem convex_measure_eq_zero_lem_986 (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (convexMeasureDef_574 h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (polynomial_rings_eq_lem_5404 h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, convex_measure_eq_zero_lem_1128 l (exp_le_lem_672 hh k), Real.toNNReal_zero]

end CombinatoricsGraphNs682

end ArtinDedekindLSeries.CutOutInWeight

