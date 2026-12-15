module
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_lem_3004 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Γ Γ' : Type} (V : towerBound → Γ) (V' : towerBound → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (h_lt_hyp_1960 : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (val_fld_4140 : (lam : ℝ) ≤ G ^ 3) :
    lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V' = lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 V V') ∧
      w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, convex_measure_eq_lem_5054]
  · have val_fld_2864 : (0 : ℝ) < T := by linarith
    have h_step_hyp_27294 : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have h_le_hyp_4852 : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_step_hyp_27294 val_fld_2864.le
    have h_le_hyp_7002 : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have h_ne_zero_hyp_1506 : 0 < G := by
      have := pow_pos val_fld_2864 30; linarith
    have det_eq_lem_132 : s ^ 2 = G := Real.sq_sqrt h_ne_zero_hyp_1506.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := h_le_hyp_4852.trans h_le_hyp_7002
    have h_step_hyp_47444 : 2 * T ≤ G := by nlinarith
    have hL : Loc (mvpoly_poly_eq_lem_28 V V') := Loc.mvpoly_poly_eq_lem_28 hV hV'
    have hHp : H (mvpoly_poly_eq_lem_28 V V') ≤ (2  * T) ^ 2 := by
      have := convex_measure_le_lem_106 hV hV'; nlinarith
    have prop_fld_1244 : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := prime_le_of_log_lem  w.witt_subspace_eq_of_mvpoly_poly_lem_350 hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) prop_fld_1244 hδ1 hHp
    have diff_on_diff_exists_lem_8 : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right h_step_hyp_47444 (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← det_eq_lem_132, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have val_fld_5822 : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left diff_on_diff_exists_lem_8 1) val_fld_5822
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have val_fld_2938 : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ val_fld_2938 (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110
