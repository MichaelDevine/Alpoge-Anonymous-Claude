module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3636 (E : SchemesCurvesNs564 L) {y z : E.w.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (t : ℝ≥0) :
    AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (tensorLiouvilleDef_126 (E.S.zmodZmodDef y) (E.S.zmodZmodDef z) - tensorLiouvilleDef_126 y z) + 2 * (2 * (t : ℝ)) * norm_integral_eq_of_measurable_lem y := by
  have hb := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_3196 E.S ((2 * t) • y) z (2 * t)
  have h_step_hyp_26672 : (E.S.zmodZmodDef ((2 * t) • y)).matrix_linear_eq_lem_3254 = (2 * t) • E.S.zmodZmodDef y := by
    show (E.S.res.primeDef_126 ((2 * t) • y)).matrix_linear_eq_lem_3254 = (2 * t) • E.S.res.primeDef_126 y
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792, ← AnalyticZeroFree.Field.CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy]
  have deriv_card_coeff_prop_lem : (E.S.zmodZmodDef z).matrix_linear_eq_lem_3254 = E.S.zmodZmodDef z := by
    show (E.S.res.primeDef_126 z).matrix_linear_eq_lem_3254 = E.S.res.primeDef_126 z
    rw [← AnalyticZeroFree.Field.CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hz]
  have hyc : norm_integral_eq_of_measurable_lem ((2 * t) • y).matrix_linear_eq_lem_3254 = ((2 * t : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem y := by
    rw [FilteredRingGrading.abs_eq_lem_792, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy, convex_measure_eq_lem_6884]
  rw [h_step_hyp_26672, deriv_card_coeff_prop_lem, convex_measure_eq_lem_1146, hyc] at hb
  have e : AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.nu_2 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 y z := by
    unfold AnalyticZeroFree.defect
    rw [convex_measure_le_lem_1476]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem artin_galois_le_lem_324 {Z P Q d : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_ne_zero_hyp_604 : 0 < Q) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have h_diff_hyp : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have matrix_linear_exists_lem_1318 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_hyp_604 hP0) (mul_pos hP0 (pow_pos h_diff_hyp 7))
  rw [div_le_iff₀ (by linarith)]
  have has_deriv_eq_lem_62 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [has_deriv_eq_lem_62, hh]

theorem artin_galois_le_lem_1722 {Z P Q ε ny nz Δ : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hP1 : 1 ≤ P) (h_ne_zero_hyp_604 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have h_diff_hyp : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff_hyp.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have matrix_linear_exists_lem_1318 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_hyp_604 hP0) (mul_pos hP0 (pow_pos h_diff_hyp 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem artin_galois_le_lem_1844 {Z P Q Δ : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have h_diff_hyp : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff_hyp 30)) hQ
  have matrix_linear_exists_lem_1318 : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_ne_zero_hyp_604 hP0) (mul_pos hP0 (pow_pos h_diff_hyp 7))
  have h_le_hyp_7250 : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 10; norm_num at this; linarith
  have h_le_hyp_15314 : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 29; norm_num at this; linarith
  have h_eq_hyp_1636 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h_le_hyp_2190 : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have h_eq_hyp_6798 : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_eq_hyp_1636 (pow_nonneg h_diff_hyp.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left h_le_hyp_15314 h_diff_hyp.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have h_norm_lt_hyp_22 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) h_le_hyp_7250
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left h_le_hyp_2190 (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 h_eq_hyp_6798)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have matrix_linear_eq_lem_9940 : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [matrix_linear_eq_lem_9940]
  linarith

theorem artin_galois_le_lem_3268 {Z P Q Δ deriv_norm_integral_le_lem : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : deriv_norm_integral_le_lem ≤ 2 * Z) :
    deriv_norm_integral_le_lem * √(Δ / 2) ≤ Q / 25 := by
  have h_diff_hyp : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff_hyp.ne'
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff_hyp 30)) hQ
  have h_le_hyp_9442 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 8; norm_num at this; linarith
  have h_le_hyp_14030 : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 20; norm_num at this; linarith
  have h_eq_hyp_1636 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_le_hyp_5894 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_eq_hyp_1636 (pow_nonneg h_diff_hyp.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left h_le_hyp_14030 (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_ne_zero_hyp_604.le (by linarith), ?_⟩
    have h_dvd_hyp_98 : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left h_le_hyp_9442 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_ne_zero_hyp_604.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have matrix_linear_eq_lem_662 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [matrix_linear_eq_lem_662]
    linarith
  calc deriv_norm_integral_le_lem * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem artin_galois_eq_zero_lem_492 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a b : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q) (n : E.S.X), E.ArtinGaloisNs1154 m a q → E.ArtinGaloisNs1154 m b q →
      MatrixLinearNs1134 X → sumDef_634 m a b = 0 → tensorLiouvilleDef_126 (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 b q X) ≤ (E.Z ^ k')⁻¹ → E.S.convex_measure_eq_lem_7024 n = 0 →
      dist n Chain2.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) n + E.S.b (E.ℛ.matrix_linear_exists_lem_470 b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := artin_galois_le_lem_2974 (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX h_step_hyp_9926 h_step_hyp_26672 hvol hdist => ?_⟩
  have h_step_hyp_40588 : E.ConvexMeasureSitesNs2 c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.matrixDef_284 := (le_max_right _ _).trans hE.1
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ val_fld_588 (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have val_fld_5822 : 1 ≤ E.sc.T := (one_le_pow₀ val_fld_588).trans hZT
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ val_fld_5822 (by omega)).trans h_step_hyp_55652)
  have h_ne_zero_hyp_1696 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_diff_hyp _) hβ
  have hmem : ∀ {a' : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m a' q → (E.ℛ.matrix_linear_exists_lem_470 a' q X, E.ℛ.matrix_linear_exists_lem_470 a' q X) ∈ artinGaloisDef_328 E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have h_step_hyp_56996 : (E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have h_norm_sum_le_hyp_2 : (E.ℛ.matrix_linear_exists_lem_470 b q X).integrable_integral_eq_of_tendsto_lem = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_step_hyp_16176 : ∀ {a' : ConvexMeasureNs884 L}, E.ArtinGaloisNs1154 m a' q → norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a' q X) ≤ E.Z := fun hF =>
    sq_le (convex_measure_eq_zero_lem_728 _) h_diff_hyp.le (hc₀ E h_step_hyp_40588 m q _ X hF hX)
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨ha.1, ha.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha.2.2.2.1⟩
  have val_prod_le_lem_4 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m b := ⟨hb.1, hb.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hb.2.2.2.1⟩
  have hip := ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) (by omega) core_arithmetic_prop_lem_2528 val_prod_le_lem_4 ha.2.2.2.2 hX
  rw [h_step_hyp_9926, sub_zero] at hip
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := val_fld_2864.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg val_fld_2864.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos val_fld_2864 3) (pow_le_pow_right₀ val_fld_5822 (by omega)))
            (pow_nonneg val_fld_2864.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos h_diff_hyp _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 (by omega))
  have h_step_hyp_1202 : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have h_abs_hyp_44 : |tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans h_ideal_eq_hyp_18
  have hny := h_step_hyp_16176 ha
  have hnz := h_step_hyp_16176 hb
  have hns : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) ≤ 2 * E.Z := by
    have h1 := convex_measure_le_lem_3988 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 b q X)
    have h0 := convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X)
    have h2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hny 2
    have h3 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hnz 2
    have h4 := (le_abs_self _).trans (h_abs_hyp_44.trans h_step_hyp_1202)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ val_fld_588
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_step_hyp_21682 : E.g.β = Q * P := by rw [h_step_hyp_55996, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_le_hyp_13352 : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have h_step_hyp_15774 : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_step_hyp_15774, h_step_hyp_21682] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_eq_hyp_5750 : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [h_step_hyp_21682, pow_add, ← hP]
  have h_le_hyp_7296 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have h_norm_le_hyp_128 : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le (pow_nonneg h_diff_hyp.le _)), h_eq_hyp_5750]
  have matrix_linear_exists_lem_1318 : 0 < t := by
    rw [← NNReal.coe_pos, h_norm_le_hyp_128]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff_hyp 30)) h_le_hyp_13352) hP0)
      (mul_pos hP0 (pow_pos h_diff_hyp 7))
  have h_step_hyp_7254 := ArtinDedekindLSeries.ConvexMeasureIncNs.sector E.S.norm_iff_lem h_step_hyp_56996 h_norm_sum_le_hyp_2 n hvol matrix_linear_exists_lem_1318
  have hD1 := artin_galois_le_lem_3636 E h_step_hyp_56996 h_norm_sum_le_hyp_2 t
  have val_fld_5152 := artin_galois_le_lem_3636 E h_norm_sum_le_hyp_2 h_step_hyp_56996 t
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 b q X)), convex_measure_eq_lem_500 (E.ℛ.matrix_linear_exists_lem_470 b q X)] at val_fld_5152
  try push_cast at h_step_hyp_7254
  rw [h_norm_le_hyp_128] at h_step_hyp_7254 hD1 val_fld_5152
  have h_step_hyp_37026 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X)) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := h_step_hyp_26672
  have hε : tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X)) (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 b q X)) - tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← h_le_hyp_7296, div_eq_mul_inv]
    linarith [neg_abs_le (tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 b q X))]
  have hd : dist n Chain2.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
    rw [hA, h_step_hyp_21682] at hdist
    exact hdist
  have h_eq_zero_hyp_90 : ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_56996, mul_zero]
  have h_eq_zero_hyp_40 : ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 b q X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_norm_sum_le_hyp_2, mul_zero]
  have h_le_hyp_10234 := add_nonneg (AnalyticZeroFree.prime_le_lem_114 E.S.norm_iff_lem h_eq_zero_hyp_90 h_eq_zero_hyp_40) (AnalyticZeroFree.prime_le_lem_114 E.S.norm_iff_lem h_eq_zero_hyp_40 h_eq_zero_hyp_90)
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff_hyp 30)) h_le_hyp_13352
  have h_tot_deg_le_hyp_72 := artin_galois_le_lem_1722 IsConvexMeasureExistsPred82 hP1 h_ne_zero_hyp_604 hε hny hnz (add_le_add hD1 val_fld_5152)
  have linear_recurrence_eq_lem_486 := artin_galois_le_lem_324 IsConvexMeasureExistsPred82 hP1 h_ne_zero_hyp_604 dist_nonneg hd
  have linear_recurrence_eq_lem_500 := artin_galois_le_lem_1844 IsConvexMeasureExistsPred82 hP1 h_le_hyp_13352 h_tot_deg_le_hyp_72
  have linear_recurrence_eq_lem_320 := artin_galois_le_lem_3268 IsConvexMeasureExistsPred82 hP1 h_le_hyp_13352 h_tot_deg_le_hyp_72 hns
  rw [← hP, ← h_step_hyp_55996]
  have h_le_hyp_14732 : E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) n + E.S.b (E.ℛ.matrix_linear_exists_lem_470 b q X) n -
      dist n Chain2.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 a q X) ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 b q X) +
        AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 b q X) ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) *
        √((AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 a q X) ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 b q X) +
          AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 b q X) ((2 * t) • E.ℛ.matrix_linear_exists_lem_470 a q X)) / 2) ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b q X) n := h_step_hyp_7254
  linarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, h_le_hyp_14732]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624

end
