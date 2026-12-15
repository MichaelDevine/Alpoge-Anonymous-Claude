module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs2462ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs760ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs1300ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs1432WittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisNs3020ArtinGaloisNe
public import Proofs.ArtinGalois.QuantitativeSmul
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart5
public import Proofs.CoreArithmetic.ArtinGaloisNs586CoreArithmeticLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

theorem artin_galois_lt_lem_742 {T G e Λ d c : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have val_fld_2864 : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_lt_hyp_1600 : e ≤ 1 := le_trans he1 (by rw [div_le_one val_fld_2864]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have h_le_hyp_6002 : d ≤ G := hd.trans h_step_hyp_47444
  have polyCoeffSumDef_2 : c ≤ G := hc.trans h_step_hyp_47444
  have h_step_hyp_52294 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul polyCoeffSumDef_2 hS (by linarith) h_ne_zero_hyp_1506.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg h_ne_zero_hyp_1506.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left h_lt_hyp_1600 (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul h_le_hyp_6002 (by linarith) hE h_ne_zero_hyp_1506.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have deriv_coeff_nat_deg_le_lem_6 : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have h_step_hyp_51940 : G ≠ 0 := h_ne_zero_hyp_1506.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have h_eq_hyp_1110 : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := deriv_coeff_nat_deg_le_lem_6.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le h_lt_hyp_1600
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg h_ne_zero_hyp_1506.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have h_lt_hyp_780 : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos h_ne_zero_hyp_1506 19) (mul_pos (by norm_num) (pow_pos he 18))) h_eq_hyp_1110
  have h_eq_hyp_7502 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_lt_hyp_780]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_le_lem_1428 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (ha' : ArtinGaloisNs2378 w sc c B m' a') (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m' q') {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    -(sc.e * sc.T ^ 2) ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q' X') := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  obtain ⟨h_card_hyp_30, hIn, -⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 h_card_hyp_30
  have hxa := R.approx X ha hq hX
  have h_step_hyp_20434 := R.approx X' ha' hq' hX'
  have hM := ArtinGaloisNs1432.artin_galois_le_lem_574 R hc ha ha' hq hq' hX hX'
  have h_step_hyp_34028 := artin_galois_lt_lem_742 hT h_step_hyp_47444 he he1 sc.prop_fld_1558 (by linarith [w.card_lt_lem.le, w.finrank_card_le_lem_22]) h_card_hyp_30
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.convex_measure_le_lem_442 hxa h_step_hyp_20434 he hS1 hS1 hK0 sc.ω hIn hM h_step_hyp_34028
  have h_dvd_hyp_98 : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have val_fld_3424 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at key
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := convex_measure_eq_zero_lem_728 _
  have h_ne_zero_hyp_2016 : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_16180 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ sc.T := ArtinGaloisNs2462.artin_galois_le_lem_1068 R hc ha hq hX
  have h_le_hyp_15124 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') ≤ sc.T := ArtinGaloisNs2462.artin_galois_le_lem_1068 R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have norm_le_lem_480 : r ^ 2 = (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h_mem_hyp_1330 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have matrix_linear_eq_lem_5150 : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have h_step_hyp_12644 : r ^ 2 = norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e) + norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') ^ 2 +
      2 * (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [norm_le_lem_480]; ring
  have h1 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_hyp_16180 he.le
  have h_eq_hyp_8490 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_15124 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_mem_hyp_1330 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, matrix_linear_eq_lem_5150, h_step_hyp_12644, h1, h_eq_hyp_8490, h2, h3, h4, h5, he]

theorem convex_measure_le_of_zmod_lem_148 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  obtain ⟨h_card_hyp_30, hIn, -⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 h_card_hyp_30
  have hxa := R.approx X ha hq hX
  have hFa := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 val_fld_5822 he h_lt_hyp_1600 hH
  have hM := ArtinGaloisNs1300.convex_measure_le_of_zmod_lem_36 R hc ha hq hX IsConvexMeasureExistsPred82
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_hyp_34028 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586.core_arithmetic_lt_lem_714 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 le_rfl
    val_fld_2864.le le_rfl (by linarith [w.card_lt_lem.le, w.finrank_card_le_lem_22]) h_card_hyp_30 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.convex_measure_le_lem_442 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_hyp_34028
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  rw [h_dvd_hyp_98, val_fld_2760] at key
  have h_ne_zero_hyp_280 : 0 ≤ H Z := by rw [← val_fld_2760]; positivity
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_16180 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ sc.T := ArtinGaloisNs2462.artin_galois_le_lem_1068 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have norm_le_lem_480 : r ^ 2 = (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have h_mem_hyp_1330 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have matrix_linear_eq_lem_5150 : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_hyp_12644 : r ^ 2 = norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [norm_le_lem_480]; ring
  have h1 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_hyp_16180 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_mem_hyp_1330 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right val_fld_5822 he.le
    linarith
  linarith only [key, hD, matrix_linear_eq_lem_5150, h_step_hyp_12644, h1, h2, h3, h4, h5, he]

theorem convex_measure_le_of_zmod_lem_84 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (MatrixLinearNs2220 : WittSubspaceNs122) (hB : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -sumDef_566 m a - sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.tot_deg_le_lem_36
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_7704 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith)
  have h_lt_hyp_1600 : sc.e ≤ 1 := by linarith
  obtain ⟨h_card_hyp_30, hIn, -⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.finrank_card_le_lem_22 h_card_hyp_30
  have hnn : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) := (convex_measure_eq_lem_916 (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.W) MatrixLinearNs2220)).1
  have val_fld_4070 : 0 ≤ norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := convex_measure_eq_zero_lem_728 _
  have hN : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := convex_measure_eq_zero_lem_728 (MatrixLinearNs2220.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_1686 w MatrixLinearNs2220 val_fld_5822 he h_lt_hyp_1600 hN
  have hM := ArtinGaloisNs3020.artin_galois_le_lem_3088 R hc ha hq hX MatrixLinearNs2220
  have h_step_hyp_32862 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_step_hyp_34028 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs586.core_arithmetic_lt_lem_714 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_step_hyp_47444 he he1 sc.prop_fld_1558 h_step_hyp_32862 le_rfl
    val_fld_2864.le le_rfl (by linarith [w.card_lt_lem.le, w.finrank_card_le_lem_22]) h_card_hyp_30 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.convex_measure_le_lem_442 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_step_hyp_34028
  have h_dvd_hyp_98 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have val_fld_3424 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ val_fld_3424]]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at key
  have prop_fld_1538 : 0 ≤ sumDef_566 m a := by
    unfold sumDef_566 IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_nonempty_hyp_44 : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have h_step_hyp_39898 : sumDef_566 m a ≤ sc.T ^ 2 / 4 := ConvexMeasureNs760.convex_measure_le_lem_224 ha h_nonempty_hyp_44
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_16180 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ sc.T := ArtinGaloisNs2462.artin_galois_le_lem_1068 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a :=
    Real.sq_sqrt (by positivity)
  have h_sum_hyp_338 : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ val_fld_4070 hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have matrix_linear_eq_lem_5150 : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_step_hyp_5602 : s ^ 2 = norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e) + sc.e * sc.e +
      norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a := by rw [det_eq_lem_132]; ring
  have h1 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_step_hyp_16180 he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_sum_hyp_338 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_hyp_7704 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right val_fld_5822 he.le
    linarith
  linarith only [key, hD, matrix_linear_eq_lem_5150, h_step_hyp_5602, h1, h2, h3, h4, h5, he]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814
