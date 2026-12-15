module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart4
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3

@[expose] public section

open Filter Topology
open scoped NNReal
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' : X} {x : ℕ → X}

theorem abs_eq_zero_lem_126 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, ConvexMeasureNs1122 n n' (x i)) :
    ConvexMeasureNs1122 n n' (absDef_120 x k) := by
  induction k with
  | zero => exact convex_measure_eq_zero_lem_1000 n n'
  | succ k ih => exact ConvexMeasureNs1122.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem core_arithmetic_eq_zero_lem_106 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, ConvexMeasureNs1122 n n' (x i))
    (h0 : ∀ i < k, tensorLiouvilleDef_126 n (x i) = 0) : tensorLiouvilleDef_126 n (absDef_120 x k) = 0 := by
  induction k with
  | zero => simp [absDef_120]
  | succ k ih =>
    rw [absDef_120, ConvexMeasureNs1122.convex_measure_eq_lem_5946 o (abs_eq_zero_lem_126 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem core_arithmetic_eq_lem_20356 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) = r)
    (h : ∀ i k, i < k → ConvexMeasureNs1122 (x k) (x' k) (x i) ∧ tensorLiouvilleDef_126 (x k) (x i) = 0) (k : ℕ) :
    norm_integral_eq_of_measurable_lem (absDef_120 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [absDef_120]
  | succ k ih =>
    rw [absDef_120, convex_measure_le_lem_3988, ih, hr, convex_measure_eq_lem_500, core_arithmetic_eq_zero_lem_106 (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem core_arithmetic_eq_lem_11596 (o : n ⊞₂ n' = 0) (h : ∀ i, ConvexMeasureNs1122 n n' (x i)) (k : ℕ) :
    absDef_120 (fun i => x i ⊞₂ n) k = absDef_120 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [absDef_120]
  | succ k ih =>
    have hb : ConvexMeasureNs1122 n n' (absDef_120 x k) := abs_eq_zero_lem_126 o fun i _ => h i
    rw [absDef_120, absDef_120, ih, ConvexMeasureNs1122.convex_measure_eq_lem_4540 (convex_measure_eq_zero_lem_706 o k) o (hb.abs_eq_lem_10 k) ((h k).abs_eq_lem_10 k) hb
      (h k) ((convex_measure_eq_lem_1828 o).smul k), Nat.cast_succ, ← convex_measure_mem_lem_142, one_smul]

theorem abs_eq_lem_1186 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    IsAbsPropPred60 (fun i => c • x i) k = c • IsAbsPropPred60 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [IsAbsPropPred60, ih, CoreArithmeticNs3666.convex_measure_eq_lem_5964 c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem tendsto_eq_lem_604 (o : n ⊞₂ n' = 0) (h : ∀ i, ConvexMeasureNs1122 n n' (x i)) {C : ℝ}
    (hC : ∀ k, norm_integral_eq_of_measurable_lem (absDef_120 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (IsAbsPropPred60 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (IsAbsPropPred60 (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [sum_le_lem_972, ← abs_eq_lem_1392, core_arithmetic_eq_lem_11596 o h, convex_measure_eq_lem_5054, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← convex_measure_eq_lem_2438 n]
    rw [ConvexMeasureNs1122.convex_measure_eq_lem_7224 o ((abs_eq_zero_lem_126 o fun i _ => h i).smul _) (convex_measure_eq_zero_lem_1000 n n'), ← norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_6884,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (convex_measure_eq_zero_lem_728 _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (IsAbsPropPred60 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (abs_eq_lem_1186 c _ k).symm

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
