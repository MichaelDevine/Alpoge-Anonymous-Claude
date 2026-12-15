module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart32
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod178
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart8
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart30
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem_4 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤ 100 * sc.e * sc.T :=
  J.abs_le_of_zmod_lem_8 w hX

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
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
  have h_le_hyp_7388 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_step_hyp_34028 := convex_measure_lt_lem_20 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 h_le_hyp_13906
    (by positivity) h_le_hyp_7388 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_lt_hyp_2038 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_eq_hyp_74 := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.convex_measure_le_lem_442 h_eq_hyp_1068 hFa he hS1 hS2 hK0 sc.ω hM h_eq_hyp_74
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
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

set_option maxHeartbeats 800000 in
theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_84 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122) (hB : norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 ≤ sc.T ^ 2) :
    -IsPrimeSumIntegralNeZeroPred sc.n a - 100 * sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (J.Y X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at he1
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  have hnn : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) :=
    (convex_measure_eq_lem_916 (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B)).1
  have hN : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ sc.T := by
    rw [hnn]
    have h0 := convex_measure_eq_zero_lem_728 (B.top w.A.toConvexMeasureNs210)
    nlinarith
  have val_fld_4070 : 0 ≤ norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := convex_measure_eq_zero_lem_728 _
  have hFa := artin_galois_prop_lem_1686 w B val_fld_5822 he h_lt_hyp_1600 hN
  have h_eq_hyp_1068 := J.approx X hX
  have hM := J.artin_galois_le_lem_3088 w hX B
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_hyp_34028 := convex_measure_lt_lem_20 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have h_lt_hyp_2038 : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have h_eq_hyp_74 := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.convex_measure_le_lem_442 h_eq_hyp_1068 hFa he hS1 hS2 hK0 sc.ω hM h_eq_hyp_74
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at key
  have prop_fld_1538 : 0 ≤ IsPrimeSumIntegralNeZeroPred sc.n a := by
    unfold IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_ne_zero_hyp_1368 : 0 ≤ norm_integral_eq_of_measurable_lem (J.Y X) := convex_measure_eq_zero_lem_728 _
  have hA : norm_integral_eq_of_measurable_lem (J.Y X) ≤ 2 * √sc.T := J.abs_le_lem_2132 w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt val_fld_2864.le
  have h_ne_zero_hyp_1336 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_le_hyp_11436 : √sc.T ≤ sc.T / 10 := by nlinarith
  have h_step_hyp_39898 : IsPrimeSumIntegralNeZeroPred sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.abs_le_of_zmod_lem_4 w hX
    have h_cont_hyp_184 : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := log_card_sum_le_lem_20 hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.log_le_fld_12
    have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ^ 2 = H X := convex_measure_eq_lem_5852 hX.1
    have h_step_hyp_2256 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X))
      have hcs' := abs_le_lem_606 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)
      have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (J.Y X) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA h_step_hyp_2256 (convex_measure_eq_zero_lem_728 _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have h_le_hyp_11280 : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) with h_step_hyp_21154
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [prop_fld_1538]))
  have h_le_hyp_13608 : s ≤ 2 * sc.T := by
    have h_le_hyp_7730 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_hyp_1600]) 2
    have h_exp_le_hyp_34 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ val_fld_4070 hN 2
    have h_eq_hyp_32 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have h_step_hyp_26376 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [h_le_hyp_7730, h_exp_le_hyp_34, hN2, h_step_hyp_39898, h_le_hyp_11436]
    rw [h_step_hyp_21154, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_eq_hyp_32
  have matrix_linear_eq_lem_5150 : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have h_step_hyp_5602 : s ^ 2 = norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (J.Y X) * sc.e) + sc.e * sc.e +
      norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a := by rw [det_eq_lem_132]; ring
  have h1 : norm_integral_eq_of_measurable_lem (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_13608 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_11436 he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left val_fld_5822 val_fld_2864.le; linarith) he.le
    linarith
  have core_arithmetic_eq_lem_23628 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left val_fld_5822 he.le
    linarith
  have h_le_hyp_14606 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, matrix_linear_eq_lem_5150, h_step_hyp_5602, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h_le_hyp_14606, e1, e2]

end AnalyticZeroFree
