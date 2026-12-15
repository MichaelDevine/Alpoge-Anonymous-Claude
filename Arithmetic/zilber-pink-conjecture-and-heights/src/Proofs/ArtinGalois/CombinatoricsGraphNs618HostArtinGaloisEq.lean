module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3228ConvexMeasureLe
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

section Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem artin_galois_eq_zero_lem_230 (y : FilteredRingGrading 𝔏) : v.convex_measure_eq_lem_7024 (v.nu_2 y) = 0 :=
  (v.abs_eq_zero_lem_218 y y).2.1

theorem core_arithmetic_le_lem_6818 (y y' : FilteredRingGrading 𝔏) : dist (v.nu_2 y) (v.nu_2 y') ≤ dist y y' :=
  (v.abs_eq_zero_lem_218 y y').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y')

theorem artin_galois_prop_lem_356 {y : FilteredRingGrading 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : ConvexMeasureExactNs y.matrix_linear_eq_lem_3254 φ) :
    v.T.Bounded2 (v.nu_2 y).pt.1 φ :=
  CoreArithmeticNs3228.core_arithmetic_prop_lem_248 v hφ hy

theorem artin_galois_le_lem_3220 (hm : mass_2 𝔏 = 1) (y : FilteredRingGrading 𝔏) (a : ℝ≥0) : ConvexMeasureExactNs (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have mvpoly_poly_ideal_exists_lem_42 : (y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem ≤ a := by
    have hs : ∀ β, (y.convex_measure_le_lem_8 a).step β ≤ (FilteredRingGrading.const (a : ℝ) : FilteredRingGrading 𝔏).step β := by
      intro β
      rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_3048]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := FilteredRingGrading.integrable_le_lem_14 hs
    rwa [FilteredRingGrading.card_sum_eq_lem_40, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem := by
    have hs : ∀ β, (FilteredRingGrading.const (-(a : ℝ)) : FilteredRingGrading 𝔏).step β ≤ (y.convex_measure_le_lem_8 a).step β := by
      intro β
      rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_3048]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := FilteredRingGrading.integrable_le_lem_14 hs
    rwa [FilteredRingGrading.card_sum_eq_lem_40, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem ≤ -(a : ℝ) := by linarith
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_2954, if_pos h1]
  · have h1 : ¬ β - -(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem ≤ (a : ℝ) := by push_neg; linarith
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_2954, if_neg h1, if_neg h2]

theorem artin_galois_le_lem_1314 {x : FilteredRingGrading 𝔏} (hx : ConvexMeasureExactNs2 x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.convex_measure_le_lem_8 a) ≤ 4 * norm_integral_eq_of_measurable_lem x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.convex_measure_le_lem_1708 (σ := norm_integral_eq_of_measurable_lem x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.convex_measure_le_lem_8 a) ^ 2 ≤ (4 * norm_integral_eq_of_measurable_lem x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * norm_integral_eq_of_measurable_lem x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.convex_measure_le_lem_8 a)]

theorem artin_galois_eq_zero_lem_416 {x : FilteredRingGrading 𝔏} (hx : ConvexMeasureExactNs2 x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toConvexMeasureNs1682.X, v.convex_measure_eq_lem_7024 n = 0 ∧ v.T.Bounded2 n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.nu_2 x) ≤ 4 * norm_integral_eq_of_measurable_lem x ^ 2 / a := by
  refine ⟨v.nu_2 (x.convex_measure_le_lem_8 a), artin_galois_eq_zero_lem_230 v _, artin_galois_prop_lem_356 v (by positivity) (artin_galois_le_lem_3220 v.convex_measure_eq_lem_1214 x a), ?_⟩
  calc dist (v.nu_2 (x.convex_measure_le_lem_8 a)) (v.nu_2 x) ≤ dist (x.convex_measure_le_lem_8 a) x := core_arithmetic_le_lem_6818 v _ _
    _ = dist x (x.convex_measure_le_lem_8 a) := dist_comm _ _
    _ ≤ 4 * norm_integral_eq_of_measurable_lem x ^ 2 / a := artin_galois_le_lem_1314 hx ha

end Place

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_8382 {x : h.W.M.F} (hx : CoreArithmeticNs3832 h x) : ConvexMeasureExactNs2 x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact convex_measure_eq_lem_3174 (W := h.W) hy

theorem artin_galois_eq_zero_lem_652 (p : CoreArithmeticNs226 L) {x : h.W.M.F} (hx : CoreArithmeticNs3832 h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X, (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0 ∧ (h.norm_iff_lem p).T.Bounded2 n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.norm_iff_lem p).nu_2 x) ≤ 4 * norm_integral_eq_of_measurable_lem x ^ 2 / a :=
  artin_galois_eq_zero_lem_416 (h.norm_iff_lem p) (artin_galois_eq_lem_8382 h hx) ha

end Host

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs
