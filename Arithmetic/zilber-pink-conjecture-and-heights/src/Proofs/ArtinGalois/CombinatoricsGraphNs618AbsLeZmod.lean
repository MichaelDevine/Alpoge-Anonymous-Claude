module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart8
public import Proofs.CoreArithmetic.ArtinGaloisNs586CoreArithmeticLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

set_option maxHeartbeats 800000 in
theorem ConvexMeasureNs1206.abs_le_of_zmod_lem_8 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hc : w.artinGaloisDef_1328 ≤ sc.T) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤ 100 * sc.e * sc.T := by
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
  have h_log_hyp_70 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := J.log_le_fld_12
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [MatrixLinearNs1134.H hX, w.card_le_lem_32, Nat.cast_pow, Real.log_pow]
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
  have h_log_le_hyp_608 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← val_fld_2760]; positivity
  have h_ne_zero_hyp_1368 : 0 ≤ norm_integral_eq_of_measurable_lem (J.Y X) := convex_measure_eq_zero_lem_728 _
  have hA : norm_integral_eq_of_measurable_lem (J.Y X) ≤ 2 * √sc.T := J.abs_le_lem_2132 w hX
  have prop_fld_1538 : 0 ≤ IsPrimeSumIntegralNeZeroPred sc.n a := by
    unfold IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_le_hyp_2454 : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; nlinarith
  have hN : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ hN (by linarith)
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
  obtain ⟨E, h1, hE⟩ := J.abs_zmod_le_of_prime_lem w hX hP hQ
  have h_step_hyp_52382 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
  have h_step_hyp_23358 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_step_hyp_52382]; exact h_log_hyp_70))
  have h_step_hyp_26672 : tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) ≤ tensorLiouvilleDef_126 (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W X)) := by
    rw [w.artin_galois_eq_of_prime_lem_52 hSp, w.artin_galois_eq_of_prime_lem_52 hSp]; exact AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_le_lem_922 _ _ _
  rw [w.artin_galois_eq_lem_9932 hSp hX.1, convex_measure_eq_lem_500 (w.zmodZmodDef P (J.Y X))] at h_step_hyp_26672
  have matrix_linear_mem_of_ideal_lem_42 := convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E)
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) * dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul h_step_hyp_23358 h1 dist_nonneg (by positivity)
  have h_step_hyp_12108 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) h_le_hyp_2454 (by positivity) (by positivity)
  have h_eq_hyp_9718 := abs_le.mp hE
  have h_le_hyp_14844 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_11436 he.le
  have h_step_hyp_34224 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_le_hyp_14606 : 0 ≤ sc.e * sc.T := by positivity
  have h_step_hyp_19300 : tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) ≤ IsPrimeSumIntegralNeZeroPred sc.n a + 100 * sc.e * sc.T := by
    linarith only [h_step_hyp_26672, matrix_linear_mem_of_ideal_lem_42, mvpoly_poly_tot_deg_le_lem_206, h_eq_hyp_9718.2, h_step_hyp_12108, h_le_hyp_14844, h_step_hyp_34224, h_le_hyp_14606]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e) →
      dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W X)) ≤ sc.e +
        √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
          2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
          2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 hP
    obtain ⟨E, h1, hE⟩ := J.abs_zmod_le_of_prime_lem w hX hP hQ
    rw [w.artin_galois_eq_lem_9932 hSp hX.1]
    have h_step_hyp_13120 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, hH]
    have hnc : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
      have h_eq_hyp_6180 := dist_triangle (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.zmodZmodDef P (J.Y X)) 0
      have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := (w.artin_galois_eq_lem_10470 hSp _).2
      have h2 : dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.zmodZmodDef P (J.Y X)) + dist (w.zmodZmodDef P (J.Y X)) 0 ≤
          sc.e + norm_integral_eq_of_measurable_lem (J.Y X) :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e + norm_integral_eq_of_measurable_lem (J.Y X) := h_eq_hyp_6180.trans h2
      linarith
    have hc0 := convex_measure_eq_zero_lem_728 (w.combinatoricsGraphDef_32.cone_2 P sc.n a E)
    have h_eq_hyp_9718 := abs_le.mp hE
    have hcomm : tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) =
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) := convex_measure_eq_lem_500 _ _
    have h_diff_hyp_96 : dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 = norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ^ 2 +
        norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 - 2 * tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) := abs_le_lem_16 _ _
    have h_le_hyp_7908 : dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) ^ 2 ≤
        (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
          2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [h_diff_hyp_96, h_step_hyp_13120, hcomm]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) h_le_hyp_7908⟩
    calc dist (w.zmodZmodDef P (J.Y X)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X)
        ≤ dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) + dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_le_hyp_7908)
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have h_step_hyp_14068 := (hcone P hP hQ).2
  have h_step_hyp_49376 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_log_hyp_70
  have hFa := artin_galois_prop_lem_1498 w hX.1 h_sum_hyp_338 he h_lt_hyp_1600 h_step_hyp_49376
  rw [hsq] at hFa
  have h_eq_hyp_1068 := J.approx X hX
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_hyp_13906 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 hc
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans core_arithmetic_exists_lem_828 w.finrank_card_le_lem_22
  have h_step_hyp_34028 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586.core_arithmetic_lt_lem_714 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 h_le_hyp_13906
    (Real.sqrt_nonneg _) (by linarith only [h_le_hyp_11436, hT]) hc0 hc core_arithmetic_exists_lem_828 h_step_hyp_60940 rfl rfl
  have h_eq_hyp_74 := (by linarith only [h_step_hyp_34028, h_le_hyp_7704] : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.artinGaloisDef_1328 * (√sc.T + 1) +
      w.artinGaloisDef_1328 * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
      (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_hyp_32862, h_lt_hyp_1600]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_lt_hyp_1600, h_step_hyp_47444, hT]
  have h_lt_hyp_2038 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_step_hyp_32862, h_step_hyp_47444, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.convex_measure_le_lem_442 h_eq_hyp_1068 hFa he hS1 hS2 hK0 sc.ω J.artin_galois_le_lem_506 hM h_eq_hyp_74
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98, val_fld_2760] at key
  have det_eq_lem_132 := Real.sq_sqrt h_step_hyp_14068
  have hs0 := Real.sqrt_nonneg ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
    2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have h_le_hyp_7730 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_hyp_1600]) 2
  have h_exp_le_hyp_34 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_le_hyp_9744 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have h_eq_hyp_8490 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [h_le_hyp_11436, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul h_eq_hyp_8490 h2' (by positivity) val_fld_2864.le
      _ = 1 := by field_simp
  have h_eq_hyp_32 : (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have h_eq_hyp_3464 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [h_eq_hyp_3464]
    linarith only [h_le_hyp_7730, h_exp_le_hyp_34, h_step_hyp_12108, h_le_hyp_9744, h_log_hyp_70, prop_fld_1538, h_le_hyp_11436, hT]
  have h_le_hyp_13608 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_eq_hyp_32
  have matrix_linear_eq_lem_5150 : (sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_hyp_5602 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (J.Y X) * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * IsPrimeSumIntegralNeZeroPred sc.n a + 2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [det_eq_lem_132]; ring
  have hb1 : norm_integral_eq_of_measurable_lem (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * IsPrimeSumIntegralNeZeroPred sc.n a +
      2 * ((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_13608 he.le
  have h_step_hyp_38566 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h_step_hyp_51396 : IsPrimeSumIntegralNeZeroPred sc.n a - 100 * sc.e * sc.T ≤ tensorLiouvilleDef_126 (J.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) := by
    linarith only [key, matrix_linear_eq_lem_5150, h_step_hyp_5602, hb1, hb2, h_step_hyp_38566, h_le_hyp_14844, h_step_hyp_34224, h_step_hyp_12108, h_le_hyp_14606]
  rw [abs_le]
  constructor
  · linarith only [h_step_hyp_51396]
  · linarith only [h_step_hyp_19300]

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
