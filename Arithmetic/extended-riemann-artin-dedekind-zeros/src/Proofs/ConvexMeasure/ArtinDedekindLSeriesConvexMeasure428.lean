module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisLe
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_prop_lem_428 (y : ConvexMeasureNs1988 w Γ) (X₀ : towerBound → Γ) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) {R D o : ℝ}
    (h : w.ConvexMeasureNs14 (y.Y X₀) R D o) : WittSubspaceNs42 y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ h_step_hyp_40824]
  refine ⟨g • u, IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem convex_measure_prop_of_inj_lem_6 {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : ∀ v, WittSubspaceNs42 (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : towerBound → Γ) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) :
    ∃ (hasDerivDef_8 : Fin k → w.A.M.F) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R₀),
      (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) ∧ (∀ v, w.d.D (hasDerivDef_8 v) ≤ t * D) ∧
      (∀ v, dist (hasDerivDef_8 v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, IsInjNeZeroPred ν pt →
        WittSubspaceNs42 (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((injDef_72 hν hasDerivDef_8 R₀ hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := lt_of_lt_of_le one_pos core_arithmetic_eq_lem_1284
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ h_step_hyp_40824
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have h_eq_hyp_2992 : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := ConvexMeasureNs1136.abs_exists_lem_516 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ((hu v).smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose hasDerivDef_8 hfin h_log_eq_hyp_4 hD hdu h_eq_hyp_8354 using hr
  have val_fld_5684 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R₀ := by
    intro v
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h_log_eq_hyp_4 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← log_sum_prod_exists_lem]
      exact (hasDerivDef_8 v).anti (by linarith)
    · apply abelian_heights_eq_lem_2914
      push_cast
      linarith
  have h_step_hyp_26082 : ∀ v, (hasDerivDef_8 v).convex_measure_le_lem_8 (R₀ : ℝ≥0) = hasDerivDef_8 v := by
    intro v
    obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h_log_eq_hyp_4 v
    apply FilteredRingGrading.ext
    funext a
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← log_sum_prod_exists_lem]
      exact (hasDerivDef_8 v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply abelian_heights_eq_lem_2914
      push_cast at h2
      linarith
  have h_norm_lt_hyp_44 : ∀ v, dist (hasDerivDef_8 v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (hasDerivDef_8 v) (t • (z v).Y X₀) ≤ dist (hasDerivDef_8 v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have h_step_hyp_18 : ∀ v, dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ x) ≤ 1 := by
      have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (hasDerivDef_8 v) (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) ≤ dist (hasDerivDef_8 v) x := by
      calc dist (hasDerivDef_8 v) (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) = dist ((hasDerivDef_8 v).convex_measure_le_lem_8 (R₀ : ℝ≥0)) (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) := by
            rw [h_step_hyp_26082 v]
        _ ≤ dist (hasDerivDef_8 v) x := by simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (R₀ : ℝ≥0)).dist_le_mul (hasDerivDef_8 v) x
    calc dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ x) ≤ dist (hasDerivDef_8 v) (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) + dist (x.convex_measure_le_lem_8 (R₀ : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (h_norm_lt_hyp_44 v)) e1
      _ = t * o + 3 := by ring
  refine ⟨hasDerivDef_8, val_fld_5684, hfin, hD, fun v => (h_norm_lt_hyp_44 v).trans (by linarith), fun pt matrix_linear_exists_lem_288 => ?_⟩
  obtain ⟨hg, hoff⟩ := matrix_linear_exists_lem_288
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have h_step_hyp_20590 : ∀ v, matrixDef_26 (ν v) 0 0 * pt.1 + matrixDef_26 (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [matrixDef_26] at h'
    linarith
  set E := injDef_72 hν hasDerivDef_8 R₀ val_fld_5684 with hE
  have h_ne_hyp_50 : E.MatrixLinearNs2764 (primeDef pt) :=
    convex_measure_prop_of_matrix_det_lem_2 (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) hcop h_step_hyp_20590 hasDerivDef_8 R₀ val_fld_5684
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := h_ne_hyp_50.1
  have hF : E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) = E.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) := ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E h_ne_hyp_50
  have h_step_hyp_35148 : w.A.ConvexMeasureReductionNs2 (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact MatrixLinearNs110.witt_subspace_eq_lem_3204 E hfin _
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R₀ := convex_measure_eq_of_matrix_det_lem_4 _ _ _ hasDerivDef_8 R₀ val_fld_5684
  have h_step_hyp_39358 : ConvexMeasureExactNs (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← h_eq_hyp_1778]
    exact matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E polynomial_rings_eq_lem_1442)
  have h_abs_hyp_54 : |(E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E polynomial_rings_eq_lem_1442]
    calc |∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(E.z v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := h_eq_hyp_8354 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have h_mem_hyp_2520 : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have log_height_finrank_le_lem_62 := (IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_35148 h_step_hyp_39358).smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 ξ
  apply convex_measure_prop_lem_428 _ X₀ h_step_hyp_40824
  refine ⟨ξ • (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ ?_, ?_⟩
  · rw [h_mem_hyp_2520]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).integrable_integral_eq_of_tendsto_lem|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [h_mem_hyp_2520, div_eq_inv_mul]
  · show dist (ξ • (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254)
      (ξ • ((injDef_34 hν t R₀ z X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254) ≤ o + 10 / t
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 E (injDef_34 hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) polynomial_rings_eq_lem_1442
    have has_deriv_eq_lem_62 : ∑ v, dist (E.z v) ((injDef_34 hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_step_hyp_18 v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_poly_hyp_102 := FilteredRingGrading.abs_le_lem_1176 hm (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((injDef_34 hν t R₀ z X₀).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have core_arithmetic_eq_lem_23628 : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [h_mem_hyp_2520]
          exact mul_le_mul_of_nonneg_left (h_poly_hyp_102.trans (core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62)) (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end PolynomialRingsNs52

end ArtinDedekindLSeries
