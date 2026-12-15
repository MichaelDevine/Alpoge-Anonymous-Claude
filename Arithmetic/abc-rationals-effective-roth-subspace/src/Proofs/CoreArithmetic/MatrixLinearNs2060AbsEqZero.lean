module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3666ConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' : X} {x : ℕ → X}

theorem abs_eq_zero_lem_126 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, ConvexMeasureNs1122 n n' (x i)) : ConvexMeasureNs1122 n n' (absDef_120 x k) := by
  induction k with
  | zero => exact convex_measure_eq_zero_lem_1000 n n'
  | succ k ih => exact ConvexMeasureNs1122.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem core_arithmetic_eq_zero_lem_106 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, ConvexMeasureNs1122 n n' (x i)) (h0 : ∀ i < k, tensorLiouvilleDef_126 n (x i) = 0) :
    tensorLiouvilleDef_126 n (absDef_120 x k) = 0 := by
  induction k with
  | zero => exact convex_measure_eq_zero_lem_128 n
  | succ k ih =>
    rw [absDef_120, ConvexMeasureNs1122.convex_measure_eq_lem_5946 o (abs_eq_zero_lem_126 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem core_arithmetic_eq_lem_20356 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) = r)
    (h : ∀ i k, i < k → ConvexMeasureNs1122 (x k) (x' k) (x i) ∧ tensorLiouvilleDef_126 (x k) (x i) = 0) (k : ℕ) : norm_integral_eq_of_measurable_lem (absDef_120 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [absDef_120]
  | succ k ih =>
    rw [absDef_120, convex_measure_le_lem_3988, ih, hr, convex_measure_eq_lem_500,
      core_arithmetic_eq_zero_lem_106 (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem core_arithmetic_eq_lem_11596 (o : n ⊞₂ n' = 0) (h : ∀ i, ConvexMeasureNs1122 n n' (x i)) (k : ℕ) :
    absDef_120 (fun i => x i ⊞₂ n) k = absDef_120 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [absDef_120]
  | succ k ih =>
    have abs_le_lem_984 := abs_eq_zero_lem_126 o fun i (_ : i < k) => h i
    rw [absDef_120, absDef_120, ih, ConvexMeasureNs1122.convex_measure_eq_lem_4540 (convex_measure_eq_zero_lem_706 o k) o (abs_le_lem_984.abs_eq_lem_10 k) ((h k).abs_eq_lem_10 k) abs_le_lem_984 (h k)
      ((convex_measure_eq_lem_1828 o).smul k), Nat.cast_succ, ← convex_measure_mem_lem_142, one_smul]

theorem abs_eq_lem_1186 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : IsAbsPropPred60 (fun i => c • x i) k = c • IsAbsPropPred60 x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [IsAbsPropPred60, IsAbsPropPred60, ih, CoreArithmeticNs3666.convex_measure_eq_lem_5964 _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_eq_lem_604 (o : n ⊞₂ n' = 0) (h : ∀ i, ConvexMeasureNs1122 n n' (x i)) {C : ℝ}
    (hC : ∀ k, norm_integral_eq_of_measurable_lem (absDef_120 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (IsAbsPropPred60 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, IsAbsPropPred60 (fun i => x i ⊞₂ n) k = n ⊞₂ IsAbsPropPred60 x k := fun k => by
    rw [sum_le_lem_972, sum_le_lem_972, ← abs_eq_lem_1392, ← abs_eq_lem_1392, core_arithmetic_eq_lem_11596 o h, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have IsCoreArithmeticLePred472 : ∀ k, norm_integral_eq_of_measurable_lem (IsAbsPropPred60 x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [sum_le_lem_308, convex_measure_eq_lem_6884] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (convex_measure_eq_zero_lem_728 _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (IsAbsPropPred60 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, convex_measure_le_lem_3588, IsCoreArithmeticLePred472]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (abs_eq_lem_1186 c _)]
  exact (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
