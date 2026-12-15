module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2756
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists22
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart11

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L}

private theorem artin_galois_le_lem_1148 {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (matrix_linear_eq_lem_4016 : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_eq_hyp_8490 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ matrix_linear_eq_lem_4016
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_eq_hyp_8490 h_le_hyp_6862.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have h_eq_hyp_32 : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem log_le_lem_1518 {d c G IsAbsExistsPred146 e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (h_step_hyp_41694 : c ≤ r) (h_ne_zero_hyp_1506 : 0 ≤ G) (h_mem_hyp_3442 : G ≤ r) (h_le_hyp_15264 : G ≤ r ^ 2)
    (h_le_hyp_8924 : 0 ≤ IsAbsExistsPred146) (h_poly_hyp_88 : IsAbsExistsPred146 ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_log_hyp_230 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_log_le_hyp_756 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul h_step_hyp_41694 (by linarith) (by linarith) hr0.le
  have h_step_hyp_53182 : c * (G + IsAbsExistsPred146 + 1) ≤ r * (3 * r ^ 2) := mul_le_mul h_step_hyp_41694 (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul h_step_hyp_53182 h_log_hyp_230 h_log_le_hyp_756 (by positivity)
    have e1 : 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2) = 10 * (c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have val_fld_2980 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have matrix_linear_eq_lem_9940 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul h_step_hyp_41694 hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have matrix_linear_eq_lem_662 : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have h_le_hyp_6776 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) h_log_le_hyp_756
  have matrix_linear_le_lem_2088 : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have h_ne_zero_hyp_1368 : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have matrix_linear_eq_lem_8308 : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + IsAbsExistsPred146 + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr h_ne_zero_hyp_1368
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem CombinatoricsGraphNs232.artin_galois_prop_lem_774 {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {b a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q b)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc β val_fld_1148 a) {Z X : towerBound → convexMeasureDef_696 w.D q} {U₀ : towerBound → convexMeasureDef_696 w.D val_fld_1148}
    (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U₀)) (hX : MatrixLinearNs1134 X) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (h_step_hyp_10780 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 β X o ≠ w.artinGaloisDef_1058 β Z o + w.artinGaloisDef_1058 β U₀ o) ≤ τ₀)
    (core_arithmetic_exists_lem_630 : ∀ {wittSubspaceDef_750 core_arithmetic_prop_lem_288 wz : w.W.M.F}, dist wittSubspaceDef_750 (CoreArithmeticNs896.Y U₀) ≤ sc.e →
      dist wz (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) →
        dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n b E) ≤ sc.e) →
      (∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β U₀) →
        dist (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e) →
      dist (w.zmodZmodDef P wz) (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288) ≤ sc.e →
      dist (w.zmodZmodDef P core_arithmetic_prop_lem_288) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ sc.e →
      dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ^ 2 ≤
        norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 - 2 * sumIntegralDef sc.n b a +
          2 * (sc.e * norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) +
            (7 * sc.e + 4 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) * (norm_integral_eq_of_measurable_lem (J.Y X) + sc.e))) :
    sumIntegralDef sc.n b a - 1000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      tensorLiouvilleDef_126 (J.Y X) (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  obtain ⟨h_step_hyp_21332, h_eq_hyp_734, -⟩ := convex_measure_iff_lem_102.1 hZU
  have IsConvexMeasureExistsPred82 : Loc Z := h_step_hyp_21332.1
  have hω : w.ArtinGaloisNs846 sc.ω := J.artin_galois_le_lem_506
  have he := sc.polynomial_rings_lt_lem_40
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hτ := sc.core_arithmetic_lt_lem_244
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.prop_fld_2020
    have h_eq_hyp_8490 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_eq_hyp_8490 (by norm_num)
    have h_eq_hyp_9622 : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have h_le_hyp_10232 : 0 ≤ τ₀ := (ConvexMeasureNs72.convex_measure_le_lem_3616 _).trans h_step_hyp_10780
  set h_step_hyp_38604 := √sc.T with h_step_hyp_2644
  have h_step_hyp_3462 : h_step_hyp_38604 ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_sum_hyp_338 : 10 ≤ h_step_hyp_38604 := by
    rw [h_step_hyp_2644, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T with h_step_hyp_44674
  have h_ne_zero_hyp_34 : 0 ≤ φ := Real.sqrt_nonneg _
  have h_step_hyp_44198 : φ ≤ 2 * h_step_hyp_38604 := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * h_step_hyp_38604) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [h_step_hyp_44674, coreArithmeticDef_620]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * h_step_hyp_38604) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * h_step_hyp_38604 := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_step_hyp_23350
  set z := CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z with h_step_hyp_18292
  have hx2 : norm_integral_eq_of_measurable_lem x ≤ 2 * h_step_hyp_38604 := J.abs_le_lem_2132 w hX
  have matrix_linear_eq_lem_2406 : norm_integral_eq_of_measurable_lem (CoreArithmeticNs896.Y U₀) ≤ 2 * h_step_hyp_38604 := CoreArithmeticNs896.abs_le_lem_2132 w h_eq_hyp_734
  have h_mem_hyp_2262 : H Z ≤ sc.T := by
    rw [MatrixLinearNs1134.H h_step_hyp_21332, w.card_le_lem_32, Nat.cast_pow, Real.log_pow]
    exact J.log_le_fld_12
  have hf : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ h_step_hyp_38604 := by
    rw [← Real.sqrt_sq (show 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) from dist_nonneg), convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]
    exact Real.sqrt_le_sqrt h_mem_hyp_2262
  have hz3 : norm_integral_eq_of_measurable_lem z ≤ 3 * h_step_hyp_38604 := by
    have h := CoreArithmeticNs2318.convex_measure_eq_lem_7224 (CoreArithmeticNs896.Y U₀) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) 0 0
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_2852] at h
    show dist z 0 ≤ _
    unfold norm_integral_eq_of_measurable_lem at matrix_linear_eq_lem_2406 hf
    linarith
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have h_step_hyp_21172 : 0 ≤ norm_integral_eq_of_measurable_lem z := dist_nonneg
  obtain ⟨hr, h_step_hyp_41134, h_le_hyp_15264, h_poly_hyp_88, hBf, hδ, h_le_hyp_11280⟩ := log_le_lem_1406 (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_mem_hyp_2262, h_step_hyp_47444, hT]
  have h_le_hyp_5622 : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, h_step_hyp_47444, hT]
  have h_le_hyp_6058 : w.artinGaloisDef_1328 ≤ sc.G / sc.e / 100 := hc.trans (h_step_hyp_47444.trans h_le_hyp_5622)
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) w.finrank_card_le_lem_22
  have h_step_hyp_5058 : w.artinGaloisDef_1328 * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.artinGaloisDef_1328 * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul h_le_hyp_6058 (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [h_le_hyp_6058, hr]
  obtain ⟨core_arithmetic_prop_lem_288, hyf, artin_galois_eq_lem_6832, h_step_hyp_60116⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_of_log_lem w IsConvexMeasureExistsPred82 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨wittSubspaceDef_750, hya, hda⟩ := CoreArithmeticNs896.approx U₀ h_eq_hyp_734
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.prop_fld_1558
  obtain ⟨wz, hwz, h_step_hyp_41720, h_step_hyp_56812⟩ := AnalyticZeroFree.Field.Quantitative.log_exists_lem_22 w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) h_le_hyp_11280 h_mem_hyp_1054
    hδ (by linarith) h_le_hyp_15264 h_poly_hyp_88 h_le_hyp_15264 h_step_hyp_5058 hΛ hya hyf
  have h_le_hyp_2240 : dist wz z ≤ 3 * sc.e := by
    have h := CoreArithmeticNs2318.convex_measure_eq_lem_7224 wittSubspaceDef_750 core_arithmetic_prop_lem_288 (CoreArithmeticNs896.Y U₀) (IsMvpolyPolyIdealEqZeroPred12 w.W Z)
    linarith [dist_triangle wz (wittSubspaceDef_750 ⊞₂ core_arithmetic_prop_lem_288) z]
  have h_mem_hyp_1534 : w.ConvexMeasureNs14 z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.artinGaloisDef_1328 * (sc.G + 1) + 10 * w.artinGaloisDef_1328 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_le_hyp_2240⟩
  set ρ := sc.e * norm_integral_eq_of_measurable_lem z + (7 * sc.e + 4 * φ) * (norm_integral_eq_of_measurable_lem x + sc.e) with h_step_hyp_18288
  set Q := norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem z ^ 2 - 2 * sumIntegralDef sc.n b a + 2 * ρ with h_step_hyp_17932
  have hN := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (J.names X hX) (CoreArithmeticNs896.names U₀ h_eq_hyp_734)) h_step_hyp_56812
  have h_eq_hyp_1420 : ∀ P ∈ sc.ω.S, ((∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P sc.n b E) ≤ sc.e) ∧ (∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.ConvexMeasureNs1418 P sc.n sc.τ E (w.artinGaloisDef_1058 β U₀) → dist (w.zmodZmodDef P (CoreArithmeticNs896.Y U₀)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.zmodZmodDef P wz) (w.zmodZmodDef P wittSubspaceDef_750 ⊞₂ w.zmodZmodDef P core_arithmetic_prop_lem_288) ≤ sc.e ∧
        dist wittSubspaceDef_750 core_arithmetic_prop_lem_288 ≤ dist (w.zmodZmodDef P wittSubspaceDef_750) (w.zmodZmodDef P core_arithmetic_prop_lem_288) + sc.e) →
      dist (w.zmodZmodDef P x) (w.zmodZmodDef P z) ^ 2 ≤ Q := fun P hP h =>
    core_arithmetic_exists_lem_630 hda h_le_hyp_2240 hP h.1.1 h.1.2 h.2.1 (h_step_hyp_60116 P (hω hP))
  have hN' : sc.ω.ConvexMeasureNs2124 (sc.e + sc.e + sc.e) fun P => dist (w.zmodZmodDef P x) (w.zmodZmodDef P z) ≤ √Q :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (h_eq_hyp_1420 P hP h)
  have h_ne_zero_hyp_604 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω hN (by linarith)
    have := h_eq_hyp_1420 P hP hPQ
    nlinarith [sq_nonneg (dist (w.zmodZmodDef P x) (w.zmodZmodDef P z))]
  set r := sc.G / sc.e with h_step_hyp_7974
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_log_hyp_230 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_log_le_hyp_756 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set IsAbsExistsPred146 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_step_hyp_18664
  have h_le_hyp_8924 : 0 ≤ IsAbsExistsPred146 := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [h_step_hyp_18664]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + IsAbsExistsPred146 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have h_mem_hyp_3442 : sc.G ≤ r := by linarith
  have h_le_hyp_2500 : w.artinGaloisDef_1328 ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.finrank_card_le_lem_22.trans h_le_hyp_2500
  have val_fld_5110 := log_le_lem_1518 hr he hinv hdr h_step_hyp_40126 h_le_hyp_2500 (by linarith) h_mem_hyp_3442 h_le_hyp_15264 h_le_hyp_8924 h_poly_hyp_88
  have h_le_hyp_13098 : r ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_eq_hyp_542 := artin_galois_le_lem_1148 he hr h_step_hyp_41134 h_le_hyp_13098 val_fld_5110
  have hd := w.sqrt_le_of_card_lem (J.approx X hX) h_mem_hyp_1534 he hS hS' hK sc.ω hω hN' (by linarith)
  have h_dvd_hyp_98 : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have h_ne_zero_hyp_1506 := convex_measure_le_lem_310 sc.n b a
  have h_le_hyp_10326 : sc.e * norm_integral_eq_of_measurable_lem z ≤ sc.e * (3 * h_step_hyp_38604) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_le_hyp_5268 : (7 * sc.e + 4 * φ) * (norm_integral_eq_of_measurable_lem x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * h_step_hyp_38604 + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * h_step_hyp_38604) + 7 * sc.e ^ 2 + 8 * (φ * h_step_hyp_38604) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * h_step_hyp_38604 + sc.e) =
        14 * (sc.e * h_step_hyp_38604) + 7 * sc.e ^ 2 + 8 * (φ * h_step_hyp_38604) + 4 * (sc.e * φ) := by ring
    linarith
  have h_ideal_eq_hyp_18 : sc.e * h_step_hyp_38604 ≤ h_step_hyp_38604 / 100 := by nlinarith only [he1, h_sum_hyp_338]
  have matrix_linear_eq_lem_6442 : sc.e ^ 2 ≤ sc.e * h_step_hyp_38604 := by nlinarith only [he, he1, h_sum_hyp_338]
  have h_step_hyp_8322 : sc.e * φ ≤ φ * h_step_hyp_38604 := by nlinarith only [he1, h_sum_hyp_338, h_ne_zero_hyp_34]
  have h_surj_hyp_32 : φ * h_step_hyp_38604 ≤ 2 * h_step_hyp_38604 ^ 2 := by nlinarith only [h_step_hyp_44198, h_sum_hyp_338]
  have h_le_hyp_12494 : h_step_hyp_38604 ≤ h_step_hyp_38604 ^ 2 / 10 := by nlinarith only [h_sum_hyp_338]
  have h_le_hyp_7894 : norm_integral_eq_of_measurable_lem x ^ 2 ≤ 4 * h_step_hyp_38604 ^ 2 := by nlinarith only [hx2, hx0]
  have h_le_hyp_3364 : norm_integral_eq_of_measurable_lem z ^ 2 ≤ 9 * h_step_hyp_38604 ^ 2 := by nlinarith only [hz3, h_step_hyp_21172]
  have h_le_hyp_4832 : Q ≤ (7 * h_step_hyp_38604) ^ 2 := by
    rw [h_step_hyp_17932]
    nlinarith only [h_le_hyp_7894, h_le_hyp_3364, hρ, h_ne_zero_hyp_1506, h_ideal_eq_hyp_18, matrix_linear_eq_lem_6442, h_step_hyp_8322, h_surj_hyp_32, h_le_hyp_12494, h_sum_hyp_338]
  have hsq : √Q ≤ 7 * h_step_hyp_38604 := (Real.sqrt_le_sqrt h_le_hyp_4832).trans_eq (Real.sqrt_sq (by linarith))
  have h_le_hyp_7908 : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have matrix_linear_eq_lem_5150 : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_ne_zero_hyp_604
    nlinarith only [this]
  have h_step_hyp_368 : sc.e * √Q ≤ 7 * (sc.e * h_step_hyp_38604) := by nlinarith only [hsq, he]
  have hip : tensorLiouvilleDef_126 x z = (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * h_step_hyp_38604 * (sc.e + φ) = 1000 * (sc.e * h_step_hyp_38604) + 1000 * (φ * h_step_hyp_38604) := by ring
  rw [hgoal]
  have sum_exists_lem_16 : 0 ≤ sc.e * h_step_hyp_38604 := by positivity
  have h_le_hyp_10250 : 0 ≤ φ * h_step_hyp_38604 := mul_nonneg h_ne_zero_hyp_34 (by linarith)
  linarith only [h_step_hyp_17932, h_le_hyp_7908, matrix_linear_eq_lem_5150, h_step_hyp_368, hρ, matrix_linear_eq_lem_6442, h_step_hyp_8322, sum_exists_lem_16, h_le_hyp_10250]

theorem CombinatoricsGraphNs232.convex_measure_le_of_zmod_lem_46 {q val_fld_1148 : ℕ} [NeZero q] [NeZero val_fld_1148] {b a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q b)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc β val_fld_1148 a) {Z X : towerBound → convexMeasureDef_696 w.D q} {U₀ : towerBound → convexMeasureDef_696 w.D val_fld_1148}
    (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U₀)) (hX : MatrixLinearNs1134 X) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (h_step_hyp_10780 : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 β X o ≠ w.artinGaloisDef_1058 β Z o + w.artinGaloisDef_1058 β U₀ o) ≤ τ₀) :
    sumIntegralDef sc.n b a - 1000 * √sc.T * (sc.e + coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      tensorLiouvilleDef_126 (J.Y X) (CoreArithmeticNs896.Y U₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  exact w.artin_galois_prop_lem_774 J hc CoreArithmeticNs896 hZU hX h_step_hyp_15398 h_step_hyp_10780 @fun _ _ _ hda h_step_hyp_41720 _ hP h1 h2 h3 h4 =>
    w.artin_galois_prop_lem_2756 J CoreArithmeticNs896 hZU hX ((ConvexMeasureNs72.convex_measure_le_lem_3616 _).trans h_step_hyp_10780) h_step_hyp_15398 h_step_hyp_10780 hda h_step_hyp_41720 hP h1 h2 h3 h4

end AnalyticZeroFree.Field.Quantitative
