module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs362

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem matrix_linear_eq_lem_2092 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (A : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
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

theorem convex_measure_le_lem_3916 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_eq_hyp_1778 : R ≤ R') {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u y ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • y).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h_step_hyp_17774 : dist ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • y)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [matrix_linear_eq_lem_2092 ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [matrix_linear_eq_lem_2092 ht h_eq_hyp_1778 hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) ((t • y).convex_measure_le_lem_8 (R' : ℝ≥0))
    (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • y))
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0))]

theorem convex_measure_prop_of_inj_lem_8 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_eq_hyp_1778 : R ≤ R')
    (z : Fin k → ConvexMeasureNs1988 w Γ) {o : ℝ} (hz : ∀ v, WittSubspaceNs982 (z v) (R / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z) (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  have hu0 : ∀ v, ∃ u : w.A.M.F, ConvexMeasureExactNs u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => convex_measure_le_lem_3916 ht h_eq_hyp_1778 (hu v) (hud v)
  obtain ⟨hg, -⟩ := matrix_linear_exists_lem_288
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = injDef_34 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = injDef_34 hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_step_hyp_12788 : ∀ v, D.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_hyp_47062 : ∀ v, D'.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 D D' hgg _ polynomial_rings_eq_lem_1442
  have has_deriv_eq_lem_62 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_step_hyp_12788, h_step_hyp_47062]; exact val_fld_5684 v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_poly_hyp_102 := FilteredRingGrading.abs_le_lem_1176 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (derivCoeffNatDegDef : ConvexMeasureNs2026.Data2 w.A.M k), derivCoeffNatDegDef = injDef_34 hν t Rx z X →
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (derivCoeffNatDegDef.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 := by
    intro Rx derivCoeffNatDegDef h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have h_mem_hyp_2520 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have core_arithmetic_eq_lem_23628 : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
  rw [h_mem_hyp_2520]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (h_poly_hyp_102.trans (core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62)) (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end ArtinDedekindLSeries.ConvexMeasureNs362
