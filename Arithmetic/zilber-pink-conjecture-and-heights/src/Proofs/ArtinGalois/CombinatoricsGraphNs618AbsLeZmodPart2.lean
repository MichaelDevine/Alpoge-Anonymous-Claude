module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CubeZmod178
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLeZmod
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart7
public import Proofs.CoreArithmetic.ArtinGaloisNs586CoreArithmeticLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart56
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmodPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem_4 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤ 100 * sc.e * sc.T := by
  exact J.abs_le_of_zmod_lem_8 w hc hX

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt val_fld_2864.le
  have h_ne_zero_hyp_1336 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_sum_hyp_338 : 1 ≤ √sc.T := by linarith
  have h_le_hyp_11436 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 h_sum_hyp_338 he h_lt_hyp_1600 hN2
  rw [hsq] at hFa
  have h_eq_hyp_1068 := J.approx X hX
  have hM := J.convex_measure_le_of_zmod_lem_36 w hX IsConvexMeasureExistsPred82
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_hyp_13906 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 h_card_hyp_30
  have h_eq_hyp_2854 : √sc.T ≤ sc.T := by nlinarith
  have h_step_hyp_34028 := ArtinGaloisNs586.core_arithmetic_lt_lem_714 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 h_le_hyp_13906
    (Real.sqrt_nonneg _) h_eq_hyp_2854 (by linarith [w.card_lt_lem.le, w.finrank_card_le_lem_22]) h_card_hyp_30 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_lt_hyp_2038 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_eq_hyp_74 := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.artinGaloisDef_1328 * (√sc.T + 1) +
      w.artinGaloisDef_1328 * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.convex_measure_le_lem_442 h_eq_hyp_1068 hFa he hS1 hS2 hK0 sc.ω J.artin_galois_le_lem_506 hM h_eq_hyp_74
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  rw [h_dvd_hyp_98, val_fld_2760] at key
  have h_ne_zero_hyp_1368 : 0 ≤ norm_integral_eq_of_measurable_lem (J.Y X) := convex_measure_eq_zero_lem_728 _
  have hA : norm_integral_eq_of_measurable_lem (J.Y X) ≤ 2 * √sc.T := J.abs_le_lem_2132 w hX
  have h_ne_zero_hyp_280 : 0 ≤ H Z := by rw [← val_fld_2760]; positivity
  have det_eq_lem_132 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have h_le_hyp_7730 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_hyp_1600]) 2
  have h_exp_le_hyp_34 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_le_hyp_13608 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have h_eq_hyp_32 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have h_eq_hyp_3464 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [h_eq_hyp_3464]
      linarith only [h_le_hyp_7730, h_exp_le_hyp_34, hH, h_le_hyp_11436, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_eq_hyp_32
  have matrix_linear_eq_lem_5150 : (sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have h_step_hyp_5602 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [det_eq_lem_132]; ring
  have h1 : norm_integral_eq_of_measurable_lem (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_13608 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_11436 he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_le_hyp_14606 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, matrix_linear_eq_lem_5150, h_step_hyp_5602, h1, h2, h3, h4, h5, h_le_hyp_14606]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_84 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122)
    (hB : norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -IsPrimeSumIntegralNeZeroPred sc.n a - 100 * sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (J.Y X) (B.mvpoly_poly_eq_lem_14 w.W) := by
  exact ArtinGaloisNs586.artin_galois_le_lem_3038 w J hc hX B hB

end AnalyticZeroFree.Field.Quantitative
