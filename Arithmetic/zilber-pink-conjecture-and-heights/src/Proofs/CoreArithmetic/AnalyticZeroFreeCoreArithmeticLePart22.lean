module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_le_lem_2726 (x y z : X) :
    dist z (CoreArithmeticNs176.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := CoreArithmeticNs176.convex_measure_le_lem_3406 x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : CoreArithmeticNs176.mid x y = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y (1 / 2) := rfl
  rw [e]
  linarith

theorem core_arithmetic_le_lem_4668 (x y : X) : dist x (CoreArithmeticNs176.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := core_arithmetic_le_lem_2726 x y x
  rw [dist_self] at h
  linarith

theorem core_arithmetic_le_lem_3654 (x y : X) : dist y (CoreArithmeticNs176.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := core_arithmetic_le_lem_2726 x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem core_arithmetic_le_lem_5278 (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := convex_measure_le_lem_486 x y a b
  have e1 := abs_le_lem_16 x a
  have e2 := abs_le_lem_16 y a
  have matrix_linear_eq_lem_9940 := abs_le_lem_16 x b
  have matrix_linear_eq_lem_662 := abs_le_lem_16 y b
  linarith

theorem core_arithmetic_le_lem_3132 (x y : X) : x ⊞₂ y = CoreArithmeticNs176.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [convex_measure_le_lem_1232, ← convex_measure_eq_lem_5054, smul_smul]
  norm_num

theorem core_arithmetic_le_lem_1222 {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem x ^ 2 = norm_integral_eq_of_measurable_lem A ^ 2 + r ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + 2 * r * tensorLiouvilleDef_126 A F := by
    rw [hx, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  have ny : norm_integral_eq_of_measurable_lem y ^ 2 = norm_integral_eq_of_measurable_lem B ^ 2 + r ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + 2 * r * tensorLiouvilleDef_126 B F := by
    rw [hy, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  have convexMeasureDef_254 : norm_integral_eq_of_measurable_lem S ^ 2 = norm_integral_eq_of_measurable_lem A ^ 2 + norm_integral_eq_of_measurable_lem B ^ 2 + 2 * tensorLiouvilleDef_126 A B := by rw [hS, convex_measure_le_lem_3988]
  have nu := convex_measure_le_lem_3988 x y
  have matrixDef_726 : norm_integral_eq_of_measurable_lem (S ⊞₂ (2 * r) • F) ^ 2 = norm_integral_eq_of_measurable_lem S ^ 2 + 4 * r ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + 4 * r * tensorLiouvilleDef_126 S F := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; push_cast; ring
  have duv := abs_le_lem_16 (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have h_eq_hyp_7208 := abs_le_lem_16 x y
  have h_nat_deg_eq_hyp_22 := abs_le_lem_16 A B
  have p1 := convex_measure_le_lem_3684 (x ⊞₂ y) S ((2 * r) • F)
  rw [convex_measure_eq_lem_5064] at p1
  push_cast at p1
  have p2 := convex_measure_le_lem_3684 S x y
  have core_arithmetic_ne_zero_lem_70 := convex_measure_le_lem_3684 S A (r • F)
  rw [convex_measure_eq_lem_5064, ← hx] at core_arithmetic_ne_zero_lem_70
  have matrix_linear_le_lem_512 := convex_measure_le_lem_3684 S B (r • F)
  rw [convex_measure_eq_lem_5064, ← hy] at matrix_linear_le_lem_512
  have core_arithmetic_iff_lem_736 := convex_measure_le_lem_3684 A A B
  rw [← hS, convex_measure_eq_zero_lem_266] at core_arithmetic_iff_lem_736
  have matrix_linear_eq_lem_10522 := convex_measure_le_lem_3684 B A B
  rw [← hS, convex_measure_eq_zero_lem_266] at matrix_linear_eq_lem_10522
  have val_fld_5902 := convex_measure_le_lem_3684 F x y
  rw [convex_measure_eq_lem_500 F (x ⊞₂ y)] at val_fld_5902
  have core_arithmetic_le_lem_5828 := convex_measure_le_lem_3684 F A (r • F)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, ← hx, convex_measure_eq_lem_500 F A] at core_arithmetic_le_lem_5828
  have h_eq_hyp_2622 := convex_measure_le_lem_3684 F B (r • F)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, ← hy, convex_measure_eq_lem_500 F B] at h_eq_hyp_2622
  have hr : (0 : ℝ) ≤ r := r.2
  have h_le_hyp_9824 := mul_le_mul_of_nonneg_left (le_trans (add_le_add core_arithmetic_le_lem_5828 h_eq_hyp_2622) val_fld_5902) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := convex_measure_eq_lem_500 (x ⊞₂ y) S
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 A S
  have combinatoricsGraphDef_634 := convex_measure_eq_lem_500 B S
  have combinatoricsGraphDef_290 := convex_measure_eq_lem_500 B A
  linarith

theorem core_arithmetic_eq_lem_9814 (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (tensorLiouvilleDef_126 (A ⊞₂ B) F - tensorLiouvilleDef_126 A F - tensorLiouvilleDef_126 B F) := by
  have d1 := abs_le_lem_16 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := abs_le_lem_16 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := abs_le_lem_16 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have core_arithmetic_le_lem_3474 := abs_le_lem_16 A B
  have n1 : norm_integral_eq_of_measurable_lem ((2 : ℝ≥0) • (r • F)) = 2 * r * norm_integral_eq_of_measurable_lem F := by rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]; push_cast; ring
  have polynomial_rings_not_lem_24 : norm_integral_eq_of_measurable_lem ((2 : ℝ≥0) • A) = 2 * norm_integral_eq_of_measurable_lem A := by rw [convex_measure_eq_lem_6884]; push_cast; ring
  have convexMeasureDef_106 : norm_integral_eq_of_measurable_lem ((2 : ℝ≥0) • B) = 2 * norm_integral_eq_of_measurable_lem B := by rw [convex_measure_eq_lem_6884]; push_cast; ring
  have polynomial_rings_le_lem_1608 := convex_measure_le_lem_3988 A B
  have core_arithmetic_le_lem_4728 : tensorLiouvilleDef_126 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * tensorLiouvilleDef_126 (A ⊞₂ B) F := by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_500 F]; push_cast; ring
  have core_arithmetic_le_lem_2850 : tensorLiouvilleDef_126 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * tensorLiouvilleDef_126 A F := by
    rw [convex_measure_le_lem_1476, convex_measure_eq_lem_5064]; push_cast; ring
  have core_arithmetic_le_lem_3670 : tensorLiouvilleDef_126 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * tensorLiouvilleDef_126 B F := by
    rw [convex_measure_le_lem_1476, convex_measure_eq_lem_5064]; push_cast; ring
  rw [n1, polynomial_rings_le_lem_1608, core_arithmetic_le_lem_4728] at d1
  rw [polynomial_rings_not_lem_24, n1, core_arithmetic_le_lem_2850] at d2
  rw [convexMeasureDef_106, n1, core_arithmetic_le_lem_3670] at d3
  rw [d1, d2, d3]
  linarith

theorem core_arithmetic_le_lem_6772 {a b f x y S : X} (hx : x = CoreArithmeticNs176.mid a f) (hy : y = CoreArithmeticNs176.mid b f)
    (hS : S = CoreArithmeticNs176.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := core_arithmetic_le_lem_2726 x y f
  have h2 := core_arithmetic_le_lem_3654 a f
  rw [← hx] at h2
  have h3 := core_arithmetic_le_lem_3654 b f
  rw [← hy] at h3
  have h4 := core_arithmetic_le_lem_2726 x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := core_arithmetic_le_lem_2726 a b x
  rw [← hS] at h5
  have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_2726 a b y
  rw [← hS] at core_arithmetic_eq_lem_23628
  have h7 := core_arithmetic_le_lem_4668 a f
  rw [← hx, dist_comm a x] at h7
  have h_dvd_hyp_98 := core_arithmetic_le_lem_4668 b f
  rw [← hy, dist_comm b y] at h_dvd_hyp_98
  have h_eq_hyp_32 := core_arithmetic_le_lem_5278 x y a b
  have h_step_hyp_48100 := dist_triangle f (CoreArithmeticNs176.mid x y) S
  rw [dist_comm (CoreArithmeticNs176.mid x y) S] at h_step_hyp_48100
  have h_step_hyp_13094 := pow_le_pow_left₀ dist_nonneg h_step_hyp_48100 2
  have h12 := sq_nonneg (dist f (CoreArithmeticNs176.mid x y) - dist S (CoreArithmeticNs176.mid x y))
  nlinarith

theorem core_arithmetic_le_lem_440 {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (tensorLiouvilleDef_126 (A ⊞₂ B) F - tensorLiouvilleDef_126 A F - tensorLiouvilleDef_126 B F) := by
  have key := core_arithmetic_le_lem_6772 (hx.trans (core_arithmetic_le_lem_3132 A (r • F))) (hy.trans (core_arithmetic_le_lem_3132 B (r • F)))
    (core_arithmetic_le_lem_3132 A B)
  have h_eq_hyp_5436 := core_arithmetic_eq_lem_9814 A B F r
  have h_eq_hyp_5724 : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]; push_cast; ring
  rw [h_eq_hyp_5724] at key
  nlinarith

theorem core_arithmetic_le_lem_2194 {c D t : ℝ} (hD0 : 0 ≤ D) (h_step_hyp_3686 : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem core_arithmetic_le_lem_6014 (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (tensorLiouvilleDef_126 (A ⊞₂ B) F - tensorLiouvilleDef_126 A F - tensorLiouvilleDef_126 B F)) := by
  have h1 := core_arithmetic_le_lem_1222 (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := core_arithmetic_le_lem_440 (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := convex_measure_eq_lem_7224 A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (core_arithmetic_le_lem_2194 dist_nonneg hD ?_)
  linarith

end AnalyticZeroFree
