module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

def defect (u x : FilteredRingGrading 𝔏) : ℝ := v.b u (v.nu_2 x) - tensorLiouvilleDef_126 u x

theorem core_arithmetic_eq_zero_lem_808 {x : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : x.matrix_linear_eq_lem_3254 = x := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [hx, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]

theorem prime_le_lem_114 {u x : FilteredRingGrading 𝔏} (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : 0 ≤ defect v u x := by
  have h := (v.convex_measure_eq_zero_lem_526 u x).1
  rw [core_arithmetic_eq_zero_lem_808 hu, core_arithmetic_eq_zero_lem_808 hx] at h
  unfold defect
  linarith

theorem abs_le_lem_404 {y y' : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hy' : y'.integrable_integral_eq_of_tendsto_lem = 0) {n : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n Chain2.o := by
  have h := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn v.convex_measure_eq_zero_lem_570
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, sub_zero, sub_zero, core_arithmetic_eq_zero_lem_808 hy, core_arithmetic_eq_zero_lem_808 hy'] at h
  exact h

theorem abs_le_lem_266 {y : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) {n n' : v.T.toConvexMeasureNs1682.X} (hn : v.convex_measure_eq_lem_7024 n = 0)
    (hn' : v.convex_measure_eq_lem_7024 n' = 0) : |v.b y n - v.b y n'| ≤ norm_integral_eq_of_measurable_lem y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.convex_measure_eq_lem_1024 (0 : ℝ≥0) 0 y m
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_eq_zero_lem_854]
  have h := (v.abs_eq_zero_lem_218 y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, core_arithmetic_eq_zero_lem_808 hy, core_arithmetic_eq_zero_lem_808 hz, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
  simpa [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] using h

theorem abs_le_lem_1186 {y y' x x' : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hy' : y'.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0)
    (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) :
    |v.b y (v.nu_2 x) - v.b y' (v.nu_2 x')| ≤ norm_integral_eq_of_measurable_lem y * dist x x' + dist y y' * norm_integral_eq_of_measurable_lem x' := by
  have hl := v.abs_eq_zero_lem_218 x x'
  have h1 := abs_le_lem_266 v hy (hl.2.1) ((v.abs_eq_zero_lem_218 x' x).2.1) (n := v.nu_2 x) (n' := v.nu_2 x')
  have h2 := abs_le_lem_404 v hy hy' ((v.abs_eq_zero_lem_218 x' x).2.1) (n := v.nu_2 x')
  rw [v.abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hx'] at h2
  have hd : dist (v.nu_2 x) (v.nu_2 x') ≤ dist x x' := by
    have := hl.1
    rwa [core_arithmetic_eq_zero_lem_808 hx, core_arithmetic_eq_zero_lem_808 hx'] at this
  have hy0 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y
  calc |v.b y (v.nu_2 x) - v.b y' (v.nu_2 x')|
      ≤ |v.b y (v.nu_2 x) - v.b y (v.nu_2 x')| + |v.b y (v.nu_2 x') - v.b y' (v.nu_2 x')| := abs_sub_le _ _ _
    _ ≤ norm_integral_eq_of_measurable_lem y * dist (v.nu_2 x) (v.nu_2 x') + dist y y' * norm_integral_eq_of_measurable_lem x' := add_le_add h1 h2
    _ ≤ norm_integral_eq_of_measurable_lem y * dist x x' + dist y y' * norm_integral_eq_of_measurable_lem x' := by gcongr

theorem core_arithmetic_eq_lem_20194 {x : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : v.b x (v.nu_2 x) = norm_integral_eq_of_measurable_lem x ^ 2 := by
  have h1 := (v.convex_measure_eq_zero_lem_526 x x).1
  have h2 := v.abs_le_lem_1136 x (v.nu_2 x)
  rw [v.abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 hx] at h2
  rw [core_arithmetic_eq_zero_lem_808 hx, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem core_arithmetic_prop_of_tendsto_lem_2 {x x' : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) :
    dist x x' ^ 2 - 2 * (defect v x' x + defect v x x') ≤ dist (v.nu_2 x) (v.nu_2 x') ^ 2 := by
  have hl := (v.abs_eq_zero_lem_218 x x').2.2.2.2 (v.nu_2 x) (v.nu_2 x') (v.abs_eq_zero_lem_218 x x).2.1
    (v.abs_eq_zero_lem_218 x' x').2.1
  rw [core_arithmetic_eq_zero_lem_808 hx, core_arithmetic_eq_zero_lem_808 hx', core_arithmetic_eq_lem_20194 v hx, core_arithmetic_eq_lem_20194 v hx'] at hl
  have hD := CoreArithmeticNs3666.abs_le_lem_16 x x'
  have hc := CoreArithmeticNs3666.convex_measure_eq_lem_500 x x'
  have e1 := prime_le_lem_114 v hx' hx
  have e2 := prime_le_lem_114 v hx hx'
  unfold defect at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have core_arithmetic_le_lem_1142 := dist_nonneg (x := v.nu_2 x) (y := v.nu_2 x')
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.nu_2 x) (v.nu_2 x'))]

end AnalyticZeroFree
