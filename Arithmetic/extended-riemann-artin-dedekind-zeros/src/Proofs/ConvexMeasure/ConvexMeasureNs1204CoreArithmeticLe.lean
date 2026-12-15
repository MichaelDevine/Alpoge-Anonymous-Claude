module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1232
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExistsPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1204

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem core_arithmetic_le_lem_4694 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs x R) : x.ConvexMeasureNs78 R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem convex_measure_le_lem_2624 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : x.ConvexMeasureNs78 R) : ConvexMeasureExactNs x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem convex_measure_le_lem_3570 {z : w.A.M.F} {R R' : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R) (hR : R ≤ R') :
    ConvexMeasureNs2026.ConvexMeasureNs836 z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem matrix_linear_prop_lem_1606 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).ConvexMeasureNs78 (R : ℝ≥0) := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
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
  have := FilteredRingGrading.convex_measure_prop_lem_1338 (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem convex_measure_le_lem_3458 (a : ℤ) : matrixMatrixDef_2 (matrixDef_26 a) ≤ 1 + a.natAbs := by
  unfold matrixMatrixDef_2
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrixDef_26]

private theorem log_abs_ne_zero_of_inj_lem {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) N) (hf : ∀ v, w.A.ConvexMeasureReductionNs2 (y v)) :
    w.A.ConvexMeasureReductionNs2 ((injDef_72 hν y N hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((injDef_72 hν y N hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 matrix_linear_exists_lem_288.1
  have h_step_hyp_17910 : ∀ v, matrixDef_26 (ν v) 0 0 * pt.1 + matrixDef_26 (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := matrix_linear_exists_lem_288.2 v
    simp only [matrixDef_26, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : MatrixLinearNs110.WittSubspaceNs624 w.A k := AnalyticZeroFree.matrixDetDef_88 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) y N hy hf (Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (matrixDef_26 (ν v))) (Finset.mem_univ v))
  have hoff : E.MatrixLinearNs2764 (primeDef pt) := AnalyticZeroFree.convex_measure_prop_of_matrix_det_lem_2 (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) hp h_step_hyp_17910 y N hy
  have hE : injDef_72 hν y N hy = E.toData2 := rfl
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * N :=
    AnalyticZeroFree.convex_measure_eq_of_matrix_det_lem_4 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y N hy
  have key := w.witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_4722 E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = primeDef pt := rfl
  rw [hE, hq, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hoff]
  refine ⟨MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 hf (primeDef pt), ?_⟩
  rw [h_eq_hyp_1778] at key
  exact key

private theorem ideal_mem_lem_230 {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (h_ne_zero_hyp_1034 : dist r z ≤ e) (hu : ConvexMeasureExactNs u (R / t)) (h_eq_hyp_7570 : dist u z ≤ o) :
    ∃ y, w.A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hs := AnalyticZeroFree.IsRat.convex_measure_prop_lem_1232 hr t
  have hc := IsRat.convex_measure_le_lem_8 w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs (R : ℝ≥0)
  set c := (t • r).convex_measure_le_lem_8 (R : ℝ≥0) with h_step_hyp_53444
  set m := |c.integrable_integral_eq_of_tendsto_lem| with h_step_hyp_22828
  have hcR : ConvexMeasureExactNs c R := by simpa using convex_measure_le_lem_2624 (FilteredRingGrading.convex_measure_prop_lem_1338 (t • r) (R : ℝ≥0))
  have h_abs_hyp_162 : m ≤ R := (ConvexMeasureExactNs.abs_le_lem_2132 hcR hm).2
  have hW : c.matrix_linear_eq_lem_3254.ConvexMeasureNs78 ((R : ℝ≥0) + m) := core_arithmetic_le_lem_4694 hc.range
  obtain ⟨y, hfy, h_step_hyp_21018, h_step_hyp_13630, hdy⟩ := PlacedTensorLiouville.Heights.CombinatoricsGraphNs786.convex_measure_exists_lem_386 w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left h_ne_zero_hyp_1034 t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left h_eq_hyp_7570 t.2
  have a1 : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • z)) ((t • z).convex_measure_le_lem_8 (R : ℝ≥0)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • z).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).convex_measure_le_lem_8 (R : ℝ≥0)) c ≤ t * e := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have matrix_linear_mem_lem_1702 : (t • r).integrable_integral_eq_of_tendsto_lem = 0 := hs.mean
  have a3 : dist c c.matrix_linear_eq_lem_3254 ≤ 2 * (t * e + t * o) := by
    rw [PlacedTensorLiouville.Heights.CoreArithmeticNs1618.abs_le_lem_2408 hm]
    have h1 := FilteredRingGrading.abs_le_lem_2170 hm c (t • r)
    rw [matrix_linear_mem_lem_1702, sub_zero] at h1
    have h2 := FilteredRingGrading.convex_measure_le_lem_3614 (x := t • r) (matrix_linear_prop_lem_1606 ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have polynomial_rings_le_lem_1128 : dist c.matrix_linear_eq_lem_3254 y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, convex_measure_le_lem_3570 h_step_hyp_21018 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.matrix_linear_eq_lem_3254 := h_step_hyp_13630
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • z)) ((t • z).convex_measure_le_lem_8 (R : ℝ≥0)) c y
    have := dist_triangle c c.matrix_linear_eq_lem_3254 y
    linarith

private theorem witt_subspace_le_lem_792 {k t G a N Hn h S D : ℝ} (schemes_curves_mem_lem_272 : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (h_lt_hyp_172 : 0 ≤ Hn) (h_le_hyp_10888 : Hn ≤ 2 * G)
    (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_3708 : 1 ≤ k * t := by nlinarith
  have h_lt_hyp_976 : 0 < k * t := by linarith
  have h_step_hyp_642 : k ≤ G := hka.trans haG
  have h_step_hyp_47188 : h ≤ G := hh.trans haG
  have h_le_hyp_220 : 0 ≤ k * N := mul_nonneg core_arithmetic_exists_lem_758 val_fld_4070
  have h_le_hyp_13218 : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul h_step_hyp_642 hN val_fld_4070 h_ne_zero_hyp_1506
      _ = 3 * G ^ 5 := by ring
  have h_le_hyp_4552 : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ h_le_hyp_220 h_le_hyp_13218 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul h_le_hyp_4552 h_step_hyp_47188 infPlaceFinPlaceDiscrDef (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) h_le_hyp_13218 h_le_hyp_220 (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have h_le_hyp_934 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_10546 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ val_fld_2938 (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_le_hyp_6448 : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have h_step_hyp_48100 : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ val_fld_2938 (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h_step_hyp_48100 (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with h_step_hyp_50862
  have hP0 : 0 ≤ P := by positivity
  have h_abs_le_hyp_186 : P ≤ 216009 * G ^ 16 := by linarith
  have h_prod_le_hyp_10 : D ≤ k * t * G ^ 20 + P := by linarith
  have h_mem_hyp_1110 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ h_lt_hyp_976]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left h_prod_le_hyp_10 (inv_nonneg.2 h_lt_hyp_976.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem convex_measure_prop_of_inj_abs_lem {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (log_height_finrank_log_le_lem_8 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_hyp_7066 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → ConvexMeasureNs1988 w Γ) {o : ℝ} (ho : ∀ v, WittSubspaceNs982 (z v) (R / t) o)
    (hz : ∀ v, PolynomialRingsNs52.WittSubspaceNs42 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul 3 (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  obtain ⟨val_fld_5458, -, -⟩ := mvpoly_poly_supp_mem_lem_114
  have val_fld_5822 : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) val_fld_5458
  clear val_fld_5458
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
  have h_norm_le_hyp_128 : (0 : ℝ) < (t : ℝ) := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ≥0) < t := by exact_mod_cast h_norm_le_hyp_128
  choose r hr h_ne_zero_hyp_1034 using fun v => hz v X hX
  choose u hu h_eq_hyp_7570 using fun v => ho v X hX
  have h_le_hyp_1724 : 0 ≤ o := le_trans dist_nonneg (h_eq_hyp_7570 ⟨0, core_arithmetic_exists_lem_758⟩)
  choose y hfy h_step_hyp_21018 h_step_hyp_13630 hdy using fun v => ideal_mem_lem_230 matrix_linear_exists_lem_1318 (hr v) (h_ne_zero_hyp_1034 v) (hu v) (h_eq_hyp_7570 v)
  obtain ⟨cardDef_78, h_finite_hyp_38⟩ := log_abs_ne_zero_of_inj_lem hν matrix_linear_exists_lem_288 y (2 * R + 1) h_step_hyp_21018 hfy
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := matrix_linear_exists_lem_288
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = injDef_72 hν y (2 * R + 1) h_step_hyp_21018 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = injDef_34 hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at cardDef_78 h_finite_hyp_38
  have h_step_hyp_26126 : ConvexMeasureNs2026.ConvexMeasureNs836 (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) D'.PolynomialRingsNs1248 := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 D' polynomial_rings_eq_lem_1442
  have h_eq_hyp_1778 : (D'.PolynomialRingsNs1248 : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact AnalyticZeroFree.convex_measure_eq_of_matrix_det_lem_4 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y _ h_step_hyp_21018
  have val_fld_1424 := IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 cardDef_78 (AnalyticZeroFree.matrix_linear_le_lem_470 h_step_hyp_26126)
  have val_fld_2760 := AnalyticZeroFree.IsRat.convex_measure_prop_lem_1232 val_fld_1424 (((k : ℝ≥0) * t)⁻¹)
  have val_fld_6084 := AnalyticZeroFree.IsRat.convex_measure_prop_lem_1232 val_fld_2760 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have h_lt_hyp_976 : (0 : ℝ) < k * t := mul_pos h_le_hyp_14672 h_norm_le_hyp_128
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, val_fld_6084.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have h_eq_hyp_8354 : |(D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).integrable_integral_eq_of_tendsto_lem| ≤ D'.PolynomialRingsNs1248 :=
      (ConvexMeasureExactNs.abs_le_lem_2132 (AnalyticZeroFree.matrix_linear_le_lem_470 h_step_hyp_26126) hm).2
    have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.PolynomialRingsNs1248 : ℝ) + |(D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).integrable_integral_eq_of_tendsto_lem|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 h_lt_hyp_976.le)
          rw [h_eq_hyp_1778] at h_eq_hyp_8354 ⊢
          push_cast at h_eq_hyp_8354 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ h_norm_le_hyp_128]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have h_step_hyp_25766 : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ fun v => matrixMatrixDef_2 (matrixDef_26 (ν v))
      rw [core_arithmetic_eq_lem_15176]
      have h1 : ((matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast convex_measure_le_lem_3458 (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := log_height_finrank_log_le_lem_8.1 v
      linarith
    have h_le_hyp_11342 : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have h_le_hyp_12098 : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le log_height_finrank_log_le_lem_8.2.1 log_height_finrank_log_le_lem_8.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_step_hyp_13630 v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have diff_on_diff_exists_lem_8 : Real.log (2 * ((Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have val_fld_5152 : w.d.D (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine h_finite_hyp_38.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact witt_subspace_le_lem_792 (by exact_mod_cast (by omega : 1 ≤ k)) h_mem_hyp_2636 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup h_le_hyp_11342 h_le_hyp_12098 hS val_fld_5152
  · have hY : (ConvexMeasureNs1988.smul 3 (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have h_step_hyp_47062 : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have h_step_hyp_12788 : ∀ v, D.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 D' D hgg _ polynomial_rings_eq_lem_1442
    have has_deriv_eq_lem_62 : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [h_step_hyp_47062, h_step_hyp_12788, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_poly_hyp_102 := FilteredRingGrading.abs_le_lem_1176 hm (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 htT
    have matrix_linear_eq_lem_9940 : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (h_poly_hyp_102.trans (core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62)) (inv_nonneg.2 h_lt_hyp_976.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
          linarith


end ArtinDedekindLSeries.Full.ConvexMeasureNs1204
