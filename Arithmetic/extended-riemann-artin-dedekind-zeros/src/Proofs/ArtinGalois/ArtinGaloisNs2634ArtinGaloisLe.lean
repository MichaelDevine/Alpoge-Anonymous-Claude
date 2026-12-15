module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2634

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_546 {E : SchemesCurvesNs564 L} {c : ℕ} (hE : E.ConvexMeasureSitesNs2 c) : E.Z ^ c ≤ E.g.β := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have val_fld_5822 : 1 ≤ E.sc.T := (one_le_pow₀ val_fld_588).trans hT
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.matrixDef_284 with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at h_step_hyp_55652
    rw [pow_zero]
    exact h_step_hyp_55652
  · exact hT.trans ((le_self_pow₀ val_fld_5822 (by omega)).trans h_step_hyp_55652)

theorem prime_eq_zero_lem_68 (E : SchemesCurvesNs564 L) {y : E.w.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : (E.S.zmodZmodDef y).matrix_linear_eq_lem_3254 = E.S.zmodZmodDef y := by
  show (E.S.res.primeDef_126 y).matrix_linear_eq_lem_3254 = E.S.res.primeDef_126 y
  rw [← AnalyticZeroFree.Field.CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy]

theorem artin_galois_le_lem_3636 (E : SchemesCurvesNs564 L) {y z : E.w.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (t : ℝ≥0) :
    AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (tensorLiouvilleDef_126 (E.S.zmodZmodDef y) (E.S.zmodZmodDef z) - tensorLiouvilleDef_126 y z) + 2 * (2 * (t : ℝ)) * norm_integral_eq_of_measurable_lem y := by
  have hb := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_3196 E.S ((2 * t) • y) z (2 * t)
  have h_step_hyp_26672 : (E.S.zmodZmodDef ((2 * t) • y)).matrix_linear_eq_lem_3254 = (2 * t) • E.S.zmodZmodDef y := by
    show (E.S.res.primeDef_126 ((2 * t) • y)).matrix_linear_eq_lem_3254 = (2 * t) • E.S.res.primeDef_126 y
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792, ← AnalyticZeroFree.Field.CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy]
  have hyc : norm_integral_eq_of_measurable_lem ((2 * t) • y).matrix_linear_eq_lem_3254 = ((2 * t : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem y := by
    rw [FilteredRingGrading.abs_eq_lem_792, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy, convex_measure_eq_lem_6884]
  rw [h_step_hyp_26672, prime_eq_zero_lem_68 E hz, convex_measure_eq_lem_1146, hyc] at hb
  have e : AnalyticZeroFree.defect E.S.norm_iff_lem ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.nu_2 ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 y z := by
    unfold AnalyticZeroFree.defect
    rw [convex_measure_le_lem_1476]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1804 {Z P Q ε d ny nz deriv_norm_integral_le_lem Δ : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (h_step_hyp_2442 : 0 ≤ deriv_norm_integral_le_lem) (hns : deriv_norm_integral_le_lem ≤ 2 * Z) (h_le_hyp_10234 : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + deriv_norm_integral_le_lem * √(Δ / 2) ≤ Q := by
  have h_diff_hyp : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_diff_hyp.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_diff_hyp 30)) hQ
  have h_step_hyp_16092 : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 n
  have h_le_hyp_9442 : 40000 ≤ Z ^ 8 := by have := h_step_hyp_16092 8; norm_num at this; linarith
  have h_le_hyp_7250 : 1600 ≤ Z ^ 10 := by have := h_step_hyp_16092 10; norm_num at this; linarith
  have h_le_hyp_14030 : 20000 ≤ Z ^ 20 := by have := h_step_hyp_16092 20; norm_num at this; linarith
  have h_le_hyp_15314 : 200 ≤ Z ^ 29 := by have := h_step_hyp_16092 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have h_eq_hyp_1636 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_le_hyp_5678 : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have matrix_linear_exists_lem_1318 : 0 < t := mul_pos (mul_pos h_ne_zero_hyp_604 hP0) (mul_pos hP0 (pow_pos h_diff_hyp 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have matrix_linear_eq_lem_9940 : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have h_step_hyp_55418 : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at h_step_hyp_55418
  have h_eq_hyp_6798 : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_15314 h_diff_hyp.le, mul_le_mul_of_nonneg_right (hP2.trans h_eq_hyp_1636) (pow_nonneg h_diff_hyp.le 30)]
  have h_le_hyp_5894 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_14030 hA, mul_le_mul_of_nonneg_right h_eq_hyp_1636 (pow_nonneg h_diff_hyp.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have has_deriv_eq_lem_62 : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [has_deriv_eq_lem_62, hh]
  have MatrixLinearNs352 : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have h_norm_lt_hyp_22 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos h_diff_hyp 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_7250 (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 h_le_hyp_5678
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 h_eq_hyp_6798)]
    linarith [h_step_hyp_55418, e2, matrix_linear_eq_lem_9940, h_norm_lt_hyp_22, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_ne_zero_hyp_604.le (by linarith), ?_⟩
    have h_dvd_hyp_98 : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos h_diff_hyp 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_ne_zero_hyp_604.le (by linarith)
      nlinarith [hh]
    have matrix_linear_eq_lem_662 : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [matrix_linear_eq_lem_662]
    have matrix_linear_eq_lem_8308 : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [matrix_linear_eq_lem_8308] at h_step_hyp_55418
    nlinarith [h_step_hyp_55418, e2, h_dvd_hyp_98, h4]
  have PolynomialRingsNs1402 : deriv_norm_integral_le_lem * √(Δ / 2) ≤ Q / 25 := by
    calc deriv_norm_integral_le_lem * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, MatrixLinearNs352, PolynomialRingsNs1402]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2634

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinGaloisNs2634

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_784 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.integrable_integral_eq_of_tendsto_lem = 0 → z.integrable_integral_eq_of_tendsto_lem = 0 → norm_integral_eq_of_measurable_lem y ≤ E.Z ^ κ → norm_integral_eq_of_measurable_lem z ≤ E.Z ^ κ →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef y) (E.S.zmodZmodDef z) - tensorLiouvilleDef_126 y z ≤ (E.Z ^ k')⁻¹ → E.S.convex_measure_eq_lem_7024 n = 0 → dist n Chain2.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz h_step_hyp_26672 hvol hdist => ?_⟩
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : 1 ≤ E.Z := by linarith
  obtain ⟨h_eq_hyp_4790, h_step_hyp_22400⟩ : ∃ h_eq_hyp_4790, h_eq_hyp_4790 = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have h_le_hyp_11464 : E.Z ≤ h_eq_hyp_4790 := by rw [h_step_hyp_22400]; exact le_self_pow₀ val_fld_588 (by omega)
  have h_lt_hyp_1880 : 100 ≤ h_eq_hyp_4790 := IsConvexMeasureExistsPred82.trans h_le_hyp_11464
  have h_le_hyp_5686 : 0 < h_eq_hyp_4790 := by linarith
  have hκ : E.Z ^ κ ≤ h_eq_hyp_4790 := by rw [h_step_hyp_22400]; exact pow_le_pow_right₀ val_fld_588 (by omega)
  have hβ : h_eq_hyp_4790 ^ (4 * k + 30) ≤ E.g.β := by
    rw [h_step_hyp_22400, ← pow_mul]; exact artin_galois_le_lem_546 hE
  have h_ne_zero_hyp_1696 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_le_hyp_5686 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_step_hyp_10584 : norm_integral_eq_of_measurable_lem y ≤ h_eq_hyp_4790 := hny.trans hκ
  have h_step_hyp_25994 : norm_integral_eq_of_measurable_lem z ≤ h_eq_hyp_4790 := hnz.trans hκ
  have hns : norm_integral_eq_of_measurable_lem (y ⊞₂ z) ≤ 2 * h_eq_hyp_4790 := by
    have h1 := convex_measure_le_lem_3988 y z
    have h3 : tensorLiouvilleDef_126 y z ≤ norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z := (le_abs_self _).trans (abs_le_lem_606 y z)
    have h4 : norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z ≤ h_eq_hyp_4790 * h_eq_hyp_4790 := mul_le_mul h_step_hyp_10584 h_step_hyp_25994 (convex_measure_eq_zero_lem_728 _) h_le_hyp_5686.le
    have h5 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ h_eq_hyp_4790 ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_step_hyp_10584 2
    have core_arithmetic_eq_lem_23628 : norm_integral_eq_of_measurable_lem z ^ 2 ≤ h_eq_hyp_4790 ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h_step_hyp_25994 2
    exact sq_le (convex_measure_eq_zero_lem_728 _) (by linarith) (by nlinarith [h1, h3, h4, h5, core_arithmetic_eq_lem_23628])
  obtain ⟨P, hP⟩ : ∃ P, P = h_eq_hyp_4790 ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have h_le_hyp_2190 : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ h_diff_hyp.le h_le_hyp_11464 k
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_step_hyp_21682 : E.g.β = Q * P := by rw [h_step_hyp_55996, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_le_hyp_13352 : P ^ 3 * h_eq_hyp_4790 ^ 30 ≤ Q := by
    have h_step_hyp_15774 : h_eq_hyp_4790 ^ (4 * k + 30) = P ^ 3 * h_eq_hyp_4790 ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_step_hyp_15774, h_step_hyp_21682] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_eq_hyp_5750 : E.g.β * h_eq_hyp_4790 ^ (k + 7) = Q * P * (P * h_eq_hyp_4790 ^ 7) := by rw [h_step_hyp_21682, pow_add, ← hP]
  have h_le_hyp_7296 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * h_eq_hyp_4790 ^ 24 := by
    rw [pow_mul, ← h_step_hyp_22400, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * h_eq_hyp_4790 ^ (k + 7)).toNNReal with ht
  have h_norm_le_hyp_128 : (t : ℝ) = Q * P * (P * h_eq_hyp_4790 ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le (pow_nonneg h_le_hyp_5686.le _)), h_eq_hyp_5750]
  have matrix_linear_exists_lem_1318 : 0 < t := by
    rw [← NNReal.coe_pos, h_norm_le_hyp_128]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_le_hyp_5686 30)) h_le_hyp_13352) hP0)
      (mul_pos hP0 (pow_pos h_le_hyp_5686 7))
  have h_step_hyp_7254 := ArtinDedekindLSeries.ConvexMeasureIncNs.sector E.S.norm_iff_lem hy hz n hvol matrix_linear_exists_lem_1318
  have hD1 := artin_galois_le_lem_3636 E hy hz t
  have val_fld_5152 := artin_galois_le_lem_3636 E hz hy t
  rw [convex_measure_eq_lem_500 (E.S.zmodZmodDef z), convex_measure_eq_lem_500 z] at val_fld_5152
  rw [h_norm_le_hyp_128] at h_step_hyp_7254 hD1 val_fld_5152
  have hε : tensorLiouvilleDef_126 (E.S.zmodZmodDef y) (E.S.zmodZmodDef z) - tensorLiouvilleDef_126 y z ≤ 2 / (P ^ 4 * h_eq_hyp_4790 ^ 24) := by
    rw [← h_le_hyp_7296, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg h_diff_hyp.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n Chain2.o ≤ Q * P * h_eq_hyp_4790 * h_eq_hyp_4790 ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * h_eq_hyp_4790 := by rw [h_step_hyp_21682, h_step_hyp_22400, pow_succ]; ring
    rw [hA, e1] at hdist
    have h_le_hyp_14466 : 0 ≤ Q * P * h_eq_hyp_4790 := mul_nonneg (by rw [← h_step_hyp_21682]; exact h_ne_zero_hyp_1696.le) h_le_hyp_5686.le
    have : Q * P * h_eq_hyp_4790 * 1 ≤ Q * P * h_eq_hyp_4790 * h_eq_hyp_4790 ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) h_le_hyp_14466
    linarith
  have h_eq_zero_hyp_90 : ((2 * t) • y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hy, mul_zero]
  have h_eq_zero_hyp_40 : ((2 * t) • z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hz, mul_zero]
  have h_le_hyp_10234 := add_nonneg (AnalyticZeroFree.prime_le_lem_114 E.S.norm_iff_lem h_eq_zero_hyp_90 h_eq_zero_hyp_40) (AnalyticZeroFree.prime_le_lem_114 E.S.norm_iff_lem h_eq_zero_hyp_40 h_eq_zero_hyp_90)
  have key := artin_galois_prop_lem_1804 h_lt_hyp_1880 hP1 h_le_hyp_13352 hε dist_nonneg hd h_step_hyp_10584 h_step_hyp_25994 (convex_measure_eq_zero_lem_728 _) hns h_le_hyp_10234
    (add_le_add hD1 val_fld_5152)
  have h_coeff_mem_hyp_6 : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [h_step_hyp_55996]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_diff_hyp k) h_le_hyp_2190) h_ne_zero_hyp_1696.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ h_step_hyp_7254
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, h_coeff_mem_hyp_6]

theorem artin_galois_eq_zero_lem_104 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ y u w : E.w.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → u.integrable_integral_eq_of_tendsto_lem = 0 → w.integrable_integral_eq_of_tendsto_lem = 0 → norm_integral_eq_of_measurable_lem y ≤ E.Z ^ κ → norm_integral_eq_of_measurable_lem u ≤ E.Z ^ κ →
      norm_integral_eq_of_measurable_lem w ≤ E.Z ^ κ → tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef w) - tensorLiouvilleDef_126 u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.nu_2 (E.A • u)) + E.A * tensorLiouvilleDef_126 y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.nu_2 (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny h_eq_hyp_2426 h_step_hyp_41738 h_step_hyp_26672 => ?_⟩
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := artin_galois_le_lem_546 hE
  have h_ne_zero_hyp_1696 : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_diff_hyp _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
  have h_not_hyp_8 : (E.A • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have h_eq_hyp_822 : (E.A • w).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hw, mul_zero]
  have h_mem_hyp_3566 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_4172 E.S.res hy h_not_hyp_8 h_eq_hyp_822
  have hr1 : (E.S.res.primeDef_126 (E.A • u)).matrix_linear_eq_lem_3254 = E.A • E.S.zmodZmodDef u := by
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792]; exact congrArg _ (prime_eq_zero_lem_68 E hu)
  have norm_le_lem_480 : (E.S.res.primeDef_126 (E.A • w)).matrix_linear_eq_lem_3254 = E.A • E.S.zmodZmodDef w := by
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792]; exact congrArg _ (prime_eq_zero_lem_68 E hw)
  rw [hr1, norm_le_lem_480, convex_measure_le_lem_1476, convex_measure_le_lem_1476, convex_measure_eq_lem_6884, convex_measure_eq_lem_500 y (E.A • w), convex_measure_eq_lem_1146, convex_measure_eq_lem_500 w y, ← convex_measure_eq_lem_5054] at h_mem_hyp_3566
  have h_step_hyp_50434 : E.S.b y (E.S.nu_2 (E.A • u)) + (E.A : ℝ) * tensorLiouvilleDef_126 y w -
      norm_integral_eq_of_measurable_lem y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef w) - (E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 u w +
        2 * ((E.A : ℝ) * norm_integral_eq_of_measurable_lem w))) ≤ E.S.b y (E.S.nu_2 (E.A • (u ⊞₂ w))) := h_mem_hyp_3566
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have polynomial_rings_eq_lem_1442 : 0 < q := by rw [hq]; positivity
  have mvpolyPolyDef_862 : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have artin_galois_le_lem_2990 : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [artin_galois_le_lem_2990] at hβ
  rw [mvpolyPolyDef_862] at h_step_hyp_26672
  rw [← hq] at hny h_step_hyp_41738
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have prop_fld_1538 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg h_ne_zero_hyp_1696.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 polynomial_rings_eq_lem_1442.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef w) - (E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 u w ≤ M ^ 2 / 4 := by
    have h_step_hyp_46682 : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left h_step_hyp_26672 h_step_hyp_46682
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have h_step_hyp_11988 : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * norm_integral_eq_of_measurable_lem w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * norm_integral_eq_of_measurable_lem w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left h_step_hyp_41738 (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
    have h_dvd_hyp_98 : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h_eq_hyp_32 : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [h_dvd_hyp_98, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * norm_integral_eq_of_measurable_lem w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left h_eq_hyp_32 h_ne_zero_hyp_1696.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef w) - (E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 u w +
      2 * ((E.A : ℝ) * norm_integral_eq_of_measurable_lem w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨prop_fld_1538, hX⟩
  have hfin : norm_integral_eq_of_measurable_lem y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef w) -
      (E.A : ℝ) * (E.A : ℝ) * tensorLiouvilleDef_126 u w + 2 * ((E.A : ℝ) * norm_integral_eq_of_measurable_lem w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) polynomial_rings_eq_lem_1442.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [h_step_hyp_50434, hfin]

theorem artin_galois_eq_zero_lem_562 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ y u : E.w.W.M.F, y.integrable_integral_eq_of_tendsto_lem = 0 → u.integrable_integral_eq_of_tendsto_lem = 0 → norm_integral_eq_of_measurable_lem y ≤ E.Z ^ κ →
      E.S.b y (E.S.nu_2 (E.A • u)) ≤ E.A * tensorLiouvilleDef_126 (E.S.zmodZmodDef y) (E.S.zmodZmodDef u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hb := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_le_lem_3196 E.S y u E.A
  rw [prime_eq_zero_lem_68 E hy, prime_eq_zero_lem_68 E hu, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := artin_galois_le_lem_546 hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos h_diff_hyp k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * norm_integral_eq_of_measurable_lem y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have h_step_hyp_13280 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny h_step_hyp_13280 (by norm_num) hq, convex_measure_eq_zero_lem_728 y]
  linarith [hb, e, h1, h2]

theorem sqrt_le_lem_38 : ∀ j : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have h_diff_hyp : 0 ≤ E.Z := by linarith [E.prop_fld_1142]
  have h := artin_galois_le_lem_546 hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end ArtinDedekindLSeries.SchemesCurvesNs564

end
