module
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem matrix_linear_lt_lem_356 (a b : ℕ) (s : OnePoint K) :
    (ConvexMeasureNs412.convexMeasureDef_12 K p).up (a + b) s = (ConvexMeasureNs412.convexMeasureDef_12 K p).up a ((ConvexMeasureNs412.convexMeasureDef_12 K p).up b s) := by
  unfold ConvexMeasureNs412.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem tensor_liouville_eq_lem_944 (s : OnePoint K) : (ConvexMeasureNs412.convexMeasureDef_12 K p).up 0 s = s := by
  simp [ConvexMeasureNs412.up]

theorem core_arithmetic_eq_lem_12456 : (ConvexMeasureNs412.convexMeasureDef_12 K p).q = p := by
  rfl

variable (j : ℕ)

theorem core_arithmetic_prop_lem_3682 (ξ : CurveReduction p M) :
    ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ).PolynomialRingsNs64 = ((ConvexMeasureNs412.convexMeasureDef_12 K p).q : ENNReal) ^ j * ξ.PolynomialRingsNs64 := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (ConvexMeasureNs1422.convex_measure_eq_lem_4434 ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem core_arithmetic_eq_lem_5444 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ).ConvexMeasureNs310 := by
  simp only [ConvexMeasureNs1422.ConvexMeasureNs310] at hξ ⊢
  rw [core_arithmetic_prop_lem_3682]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem combinatorics_graph_eq_lem_660 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ).matrix_linear_le_lem_12 = ((ConvexMeasureNs412.convexMeasureDef_12 K p).q : ℝ) ^ j * ξ.matrix_linear_le_lem_12 := by
  simp only [ConvexMeasureNs1422.matrix_linear_le_lem_12]
  rw [core_arithmetic_prop_lem_3682, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem matrix_eq_lem_2380 (ξ : CurveReduction p M) (s : OnePoint K) : ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 ((ConvexMeasureNs412.convexMeasureDef_12 K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ConvexMeasureNs1422.convex_measure_eq_lem_5028, ← matrix_linear_lt_lem_356, show 1 + j = j + 1 from add_comm 1 j]

theorem core_arithmetic_prop_lem_2472 (ξ : CurveReduction p M) (s : OnePoint K) (z : M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s ((((ConvexMeasureNs412.convexMeasureDef_12 K p).q ^ j : ℕ) : ℝ≥0) • z) ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) =
      ((ConvexMeasureNs412.convexMeasureDef_12 K p).q : ℝ) ^ j * ConvexMeasureNs1422.convex_measure_le_lem_46 ((ConvexMeasureNs412.convexMeasureDef_12 K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((ConvexMeasureNs412.convexMeasureDef_12 K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((ConvexMeasureNs412.convexMeasureDef_12 K p).q : ℝ≥0) • ((((ConvexMeasureNs412.convexMeasureDef_12 K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (ConvexMeasureNs1422.convex_measure_eq_lem_4434 ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) ξ s
      ((((ConvexMeasureNs412.convexMeasureDef_12 K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← matrix_linear_lt_lem_356]
    ring

theorem core_arithmetic_eq_lem_21450 (y : M.F) : ConvexMeasureNs1422.convexMeasureDef_12 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) y) = ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) y := by
  apply ConvexMeasureNs1422.convex_measure_eq_lem_374
  intro s
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5028, ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs1422.convex_measure_eq_lem_5472]

theorem abs_eq_lem_1484 (ξ : CurveReduction p M) (y : M.F) : tensorLiouvilleDef_126 ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) = tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (ConvexMeasureNs1422.convex_measure_eq_lem_4434 ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) y)
      OnePoint.infty 0).1
    rw [core_arithmetic_eq_lem_21450] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem core_arithmetic_eq_lem_25134 (ξ : CurveReduction p M) : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) = norm_integral_eq_of_measurable_lem ξ := by
  rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 ((ConvexMeasureNs1422.convexMeasureDef_12 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (M := M))^[j] ξ) OnePoint.infty, matrix_eq_lem_2380, ConvexMeasureNs1422.convex_measure_eq_lem_4080]

theorem core_arithmetic_eq_lem_17656 : (ConvexMeasureNs412.convexMeasureDef_12 K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem artin_galois_eq_lem_1696 (a : K) : (ConvexMeasureNs412.convexMeasureDef_12 K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [ConvexMeasureNs412.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (ConvexMeasureNs412.convexMeasureDef_12 K p).det_deriv_iff_lem _

end AnalyticZeroFree.Field.PolynomialRingsNs2332
