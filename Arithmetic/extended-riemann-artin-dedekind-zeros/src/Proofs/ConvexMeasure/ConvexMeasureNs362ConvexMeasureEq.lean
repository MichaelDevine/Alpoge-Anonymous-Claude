module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
import Proofs.MatrixLinear.HeightsCoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs362

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_eq_of_inj_lem_48 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : ConvexMeasureNs2026.ConvexMeasureNs836 L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun _ => L) R (fun _ => hL)).matrixLinearDef_38.convex_measure_eq_lem_120 p = (k : ℝ≥0) • L := by
  set D := matrixDetDef_40 (A := w.A) (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass_2 = 1 := convex_measure_eq_lem_2252 w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_step_hyp_57466
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, matrixDetDef_40, matrixDef_26, ConvexMeasureNs2026.matrixDef_26, N, ]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * norm_integral_eq_of_measurable_lem L := by
    have h1 := (Heights.sum_le_of_inj_lem_18 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [Heights.core_arithmetic_eq_lem_24462 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, tensorLiouvilleDef_126 (D.z v) L ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) L := ConvexMeasureNs2026.nat_deg_exists_lem_2 D p hp L
  have hsum : ∑ v, tensorLiouvilleDef_126 (D.z v) L = k * norm_integral_eq_of_measurable_lem L ^ 2 := by
    have hz : ∀ v, tensorLiouvilleDef_126 (D.z v) L = norm_integral_eq_of_measurable_lem L ^ 2 := fun _ => convex_measure_eq_zero_lem_266 L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := abs_le_lem_16 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064] at hd
  have hF0 := convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h_le_hyp_4022 := convex_measure_eq_zero_lem_728 L
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 ≤ (k * norm_integral_eq_of_measurable_lem L) ^ 2 := pow_le_pow_left₀ hF0 h_step_hyp_16176 2
  have hle : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem matrix_linear_eq_lem_2092 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

private theorem matrix_linear_le_lem_1604 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

theorem convex_measure_eq_of_inj_lem_34 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : ConvexMeasureNs1988 w Γ) {o : ℝ}
    (hR : WittSubspaceNs982 y (R / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := matrix_linear_exists_lem_288.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y.Y X) with h_log_abs_hyp_20
  have hL : ConvexMeasureNs2026.ConvexMeasureNs836 L R := ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _
  have h_step_hyp_26934 := convex_measure_eq_of_inj_lem_48 hν L R hL polynomial_rings_eq_lem_1442
  have hY : (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).matrix_linear_eq_lem_3254 := by
    rw [← h_step_hyp_26934]
    rfl
  have h_eq_hyp_8354 : (t • y.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.integral_le_lem_12, y.mean X hX, mul_zero]
  have h_mem_hyp_3636 : (t • y.Y X).matrix_linear_eq_lem_3254 = t • y.Y X := by
    have h := MatrixLinearNs370.ConvexMeasureNs64.abs_le_lem_2408 hm (t • y.Y X)
    rw [h_eq_hyp_8354, abs_zero] at h
    exact dist_eq_zero.1 h
  have core_arithmetic_eq_lem_17526 : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have h_step_hyp_50516 : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).matrix_linear_eq_lem_3254) := by
    rw [h_mem_hyp_3636, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ core_arithmetic_eq_lem_17526, one_smul]
  rw [hY, FilteredRingGrading.abs_eq_lem_792]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.matrix_linear_eq_lem_3254)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.matrix_linear_eq_lem_3254))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).matrix_linear_eq_lem_3254)) := by rw [← h_step_hyp_50516]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.matrix_linear_eq_lem_3254 (t • y.Y X).matrix_linear_eq_lem_3254) := by
        rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (FilteredRingGrading.abs_le_lem_1176 hm L (t • y.Y X)).trans (matrix_linear_le_lem_1604 ht hu hud)
    _ = 2 * o + 1 / t := by
        have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
        linarith

end ArtinDedekindLSeries.ConvexMeasureNs362
