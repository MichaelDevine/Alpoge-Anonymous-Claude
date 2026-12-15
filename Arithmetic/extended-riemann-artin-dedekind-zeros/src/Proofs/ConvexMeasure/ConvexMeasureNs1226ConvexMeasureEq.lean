module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem convex_measure_eq_lem_3200 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    sumIntegralDef n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * IsPrimeSumIntegralNeZeroPred n (fun m μ => a m μ - θ) := by
  unfold sumIntegralDef IsPrimeSumIntegralNeZeroPred
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem convex_measure_eq_lem_2556 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem convex_measure_prop_of_log_zmod_lem_16 {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc)
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc Q b) (CoreArithmeticNs684 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • c))
    {h_step_hyp_43366 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • c)} (h_step_hyp_47580 : AbsZmodStruct2 h_step_hyp_43366) {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q b}
    (hζ : AbsZmodStruct2 ζ) (hζ' : AbsZmodStruct2 ζ') {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (ζ.Y X) (ζ'.Y X) - sumIntegralDef sc.n a b| ≤ tendstoDef sc 2 ^ 2 / 100 := by
  subst habc
  exact ArtinDedekindLSeries.ConvexMeasureNs1482.abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT CoreArithmeticNs896 IsAnalyticDetDerivLePred CoreArithmeticNs684 h_step_hyp_47580 hζ hζ' hX

private theorem tensor_liouville_le_lem_172 (hT : IsTendstoEqPred20 sc) :
    6 * (1 / sc.T) + tendstoDef sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 := by
  have val_fld_5458 : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at val_fld_5458
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_5458
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos val_fld_2864 _
  have prop_fld_558 : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hE : tendstoDef sc 2 = x⁻¹ := by
    unfold tendstoDef
    rw [hx, ← Real.rpow_neg val_fld_2864.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have h_eq_hyp_32 := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [prop_fld_558] at h_eq_hyp_32
    norm_num at h_eq_hyp_32
    linarith
  have h_dvd_hyp_98 : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have h_eq_hyp_322 : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h_dvd_hyp_98 hx0.le]
  have h_step_hyp_20156 : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← prop_fld_558, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have val_fld_2826 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_hyp_4904 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have h_le_hyp_11280 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  rw [hE]
  nlinarith

theorem convex_measure_prop_of_log_lem_20 (hθ : sc.T⁻¹ ≤ θ) (h_le_hyp_10488 : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a) (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q (fun m μ => min (a m μ) θ)) (h_step_hyp_7182 : w.ConvexMeasureNs1206 sc Q (fun m μ => a m μ - θ))
    (h_step_hyp_18618 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_16946 : w.ConvexMeasureNs1206 sc Q₂ (fun m μ => min (a m μ) θ))
    {h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)} {h_step_hyp_38028 : ZmodLogZmodStruct w sc q (fun m μ => a m μ - θ)} {h_step_hyp_50368 : ZmodLogZmodStruct w sc q' (fun m μ => a m μ - θ)}
    {h_step_hyp_44986 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • a)} (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) (h_step_hyp_43496 : AbsZmodStruct2 h_step_hyp_38028) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368)
    (h_step_hyp_25536 : AbsZmodStruct2 h_step_hyp_44986) {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_55514.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_38028.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_50368.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 := by
  set W := w.A.toConvexMeasureNs210 with hW
  set D : towerBound → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_eq_hyp_4346
  have h_step_hyp_29794 : Indep Z X' := ((convex_measure_iff_lem_102).1 h_eq_hyp_4346).2.2
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_29794 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have h_step_hyp_40914 : MatrixLinearNs1134 D := h_coeff_eq_hyp_48.1
  have hDX : Indep D X' := h_coeff_eq_hyp_48.2
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 X' (θ • IsMvpolyPolyIdealEqZeroPred12 W X') := ConvexMeasureNs1908.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) θ
  have h_step_hyp_59044 : ConvexMeasureConeNs2 D (h_step_hyp_55514.Y D) := h_step_hyp_55514.fix D h_step_hyp_40914
  have h_step_hyp_26594 : ConvexMeasureConeNs2 D (h_step_hyp_38028.Y D) := h_step_hyp_38028.fix D h_step_hyp_40914
  have h_step_hyp_37904 : ConvexMeasureConeNs2 Z (h_step_hyp_55514.Y Z) := h_step_hyp_55514.fix Z IsConvexMeasureExistsPred82
  have h_step_hyp_2202 : ConvexMeasureConeNs2 X' (h_step_hyp_50368.Y X') := h_step_hyp_50368.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → ConvexMeasureConeNs14 y := fun y h => convex_measure_eq_lem_3976 h
  have h_eq_hyp_4222 := h_step_hyp_55514.mean D h_step_hyp_40914
  have h_eq_hyp_1964 := h_step_hyp_38028.mean D h_step_hyp_40914
  have h_eq_hyp_9508 := h_step_hyp_55514.mean Z IsConvexMeasureExistsPred82
  have h_eq_hyp_6442 := nN _ h_eq_hyp_4222
  have polynomial_rings_eq_lem_7328 := nN _ h_eq_hyp_1964
  have h_eq_hyp_2720 := nN _ h_eq_hyp_9508
  have i0 : ConvexMeasureConeNs14 (0 : w.A.M.F) := nN _ (by rw [FilteredRingGrading.convex_measure_eq_zero_lem_854])
  have h_step_hyp_18360 : ConvexMeasureConeNs14 (h_step_hyp_55514.Y D ⊞₂ h_step_hyp_38028.Y D) := nN _ (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_eq_hyp_4222, h_eq_hyp_1964]; ring)
  have h_step_hyp_26560 : ConvexMeasureConeNs14 (h_step_hyp_55514.Y D ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact h_eq_hyp_6442
  have h_step_hyp_22174 : ConvexMeasureConeNs14 (h_step_hyp_55514.Y Z ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact h_eq_hyp_2720
  have WittSubspaceWeightNs10 := (convex_measure_eq_lem_7626 (W := W) hDX h_eq_hyp_6442 polynomial_rings_eq_lem_7328 h_step_hyp_18360 h_step_hyp_59044 h_step_hyp_26594 IsArtinGaloisExistsPred252 (Chain2.zmod_eventually_lem_12 X')).2.1
  have N2 := (convex_measure_eq_lem_7626 (W := W) hDX h_eq_hyp_6442 i0 h_step_hyp_26560 h_step_hyp_59044 (Chain2.zmod_eventually_lem_12 D) (Chain2.zmod_eventually_lem_12 X') IsArtinGaloisExistsPred252).2.1
  have MatrixLinearNs1366 := (convex_measure_eq_lem_7626 (W := W) h_step_hyp_29794 h_eq_hyp_2720 i0 h_step_hyp_22174 h_step_hyp_37904 (Chain2.zmod_eventually_lem_12 Z) IsArtinGaloisExistsPred252 h_step_hyp_2202).2.1
  have ArtinGaloisNs2224 := (convex_measure_eq_lem_7626 (W := W) h_step_hyp_29794 h_eq_hyp_2720 i0 h_step_hyp_22174 h_step_hyp_37904 (Chain2.zmod_eventually_lem_12 Z) (Chain2.zmod_eventually_lem_12 X') IsArtinGaloisExistsPred252).2.1
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_128, add_zero, zero_add] at WittSubspaceWeightNs10 N2 MatrixLinearNs1366 ArtinGaloisNs2224
  have matrix_linear_eq_lem_4448 := h_step_hyp_7920.finrank_abs_zmod_eq_lem D h_step_hyp_40914
  have h_eq_hyp_358 := h_step_hyp_7920.finrank_abs_zmod_eq_lem Z IsConvexMeasureExistsPred82
  have h_eq_hyp_8780 := h_step_hyp_43496.finrank_abs_zmod_eq_lem D h_step_hyp_40914
  have h_eq_hyp_4152 := h_step_hyp_28466.finrank_abs_zmod_eq_lem X' hX'
  have hpa := h_step_hyp_28466.zmod_fld_8 X' hX'
  have h_le_hyp_10594 := convex_measure_prop_of_log_zmod_lem_16 (convex_measure_eq_lem_2556 a θ) hQ h_step_hyp_55370 hT h_step_hyp_1282 h_step_hyp_7182 h_step_hyp_18618 h_step_hyp_25536 h_step_hyp_7920 h_step_hyp_43496 h_step_hyp_40914
  have hg := convex_measure_eq_lem_3200 sc.n a θ
  have h_step_hyp_43114 : tensorLiouvilleDef_126 (θ • IsMvpolyPolyIdealEqZeroPred12 W X') (h_step_hyp_50368.Y X') = θ * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X') (IsMvpolyPolyIdealEqZeroPred12 W X') := by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W X')]
  have du := abs_le_lem_16 (h_step_hyp_55514.Y D ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X') (h_step_hyp_38028.Y D)
  have h_step_hyp_4438 := abs_le_lem_16 (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W X') (h_step_hyp_50368.Y X')
  have nu := convex_measure_le_lem_3988 (h_step_hyp_55514.Y D) (θ • IsMvpolyPolyIdealEqZeroPred12 W X')
  have core_arithmetic_le_of_norm_lem_4 := convex_measure_le_lem_3988 (h_step_hyp_55514.Y Z) (θ • IsMvpolyPolyIdealEqZeroPred12 W X')
  have hs := tensor_liouville_le_lem_172 hT
  have h_lt_hyp_768 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_10488
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at matrix_linear_eq_lem_4448 h_eq_hyp_358 h_eq_hyp_8780 h_eq_hyp_4152 hpa h_le_hyp_10594
  have val_fld_5822 : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have h_step_hyp_27948 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left val_fld_5822 h_lt_hyp_768
  have h_le_hyp_10886 : (θ : ℝ) * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X') (IsMvpolyPolyIdealEqZeroPred12 W X') ≤
      θ * IsPrimeSumIntegralNeZeroPred sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) h_ne_zero_hyp_2022
  rw [du, h_step_hyp_4438, nu, core_arithmetic_le_of_norm_lem_4, WittSubspaceWeightNs10, MatrixLinearNs1366, N2, ArtinGaloisNs2224, h_step_hyp_43114]
  rw [hg] at h_le_hyp_10594
  linarith only [matrix_linear_eq_lem_4448.1, matrix_linear_eq_lem_4448.2, h_eq_hyp_358.1, h_eq_hyp_358.2, h_eq_hyp_8780.1, h_eq_hyp_8780.2, h_eq_hyp_4152.1, h_eq_hyp_4152.2, h_le_hyp_10594.1, h_le_hyp_10594.2, h_le_hyp_10886, h_step_hyp_27948, hs, val_fld_5822]

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
