module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs390AbsLe1446

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs958

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_le_lem_552 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, AnalyticZeroFree.sumIntegralDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ),
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) ((R : ℝ) / (coreArithmeticDef_2856 h : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  obtain ⟨MatrixLinearNs730, hCf⟩ := ArtinDedekindLSeries.Filter.CombinatoricsGraphNs390.combinatorics_graph_eq_of_log_abs_lem
  refine ⟨0, fun ce _ LinearRecurrenceNs138 => ⟨MatrixLinearNs730 + LinearRecurrenceNs138 + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS e q _ _ _ _ _ a _ _ 𝓔 h_coeff_eq_hyp_48 _ v core_arithmetic_eq_lem_15176
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prime_val_lt_lem_2.prop_fld_1688
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_log_le_hyp_556 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.core_arithmetic_le_lem_686])
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have := hS.log_le_fld_6
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg h_step_hyp_26740]
  have h_le_hyp_808 : (LinearRecurrenceNs138 : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show LinearRecurrenceNs138 ≤ C by omega)) hS.prop_fld_1402
  have h_le_hyp_2356 : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt h_le_hyp_6660.le
    have h_ne_zero_hyp_1336 : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.core_arithmetic_le_lem_686])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h_log_le_hyp_806 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h_le_hyp_6660)
      rw [Real.log_sqrt h_le_hyp_6660.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left h_log_le_hyp_806 h_le_hyp_6660.le
    have a2 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1336 (mul_nonneg h_le_hyp_6660.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have polynomial_rings_le_lem_1128 : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right h_le_hyp_6660.le (by linarith)
    linarith
  have h_log_hyp_262 : Real.log ((N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (LinearRecurrenceNs138 : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have h_le_hyp_10382 : (0 : ℝ) < LinearRecurrenceNs138 := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have h_log_le_hyp_414 : Real.log LinearRecurrenceNs138 ≤ Real.log Θ := Real.log_le_log h_le_hyp_10382 h_le_hyp_808
      have h_card_le_hyp_188 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.prop_fld_1410 hS.prop_fld_2256 (Nat.cast_nonneg _) h_le_hyp_6660.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul h_le_hyp_6660.ne' h_le_hyp_6660.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left h_log_le_hyp_414 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.prop_fld_2256 h_log_le_hyp_556
      have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left h_card_le_hyp_188 (Nat.cast_nonneg LinearRecurrenceNs138 : (0 : ℝ) ≤ LinearRecurrenceNs138)
      have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_right h_le_hyp_808 (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.exp_le_lem_612]
  have h_le_hyp_1724 : 0 < ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_1830 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hlo : Real.log (ConvexMeasureNs1482.tendstoDef sc 5)⁻¹ ≤ Θ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.log_inv, Real.log_rpow val_fld_2864]
    linarith [Real.log_nonneg val_fld_5822]
  have hϖ : (coreArithmeticDef_2856 h : ℝ) = 2 / 5 * h := by
    unfold coreArithmeticDef_2856
    exact Real.coe_toNNReal _ (by linarith)
  have h_ne_zero_hyp_1776 : (0 : ℝ) < coreArithmeticDef_2856 h := by rw [hϖ]; linarith
  have hR : Θ ^ MatrixLinearNs730 * (1 + Real.log (ConvexMeasureNs1482.tendstoDef sc 5)⁻¹) ≤ (R : ℝ) / (coreArithmeticDef_2856 h : ℝ) := by
    calc Θ ^ MatrixLinearNs730 * (1 + Real.log (ConvexMeasureNs1482.tendstoDef sc 5)⁻¹) ≤ Θ ^ MatrixLinearNs730 * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.core_arithmetic_le_lem_686]) (pow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (MatrixLinearNs730 + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.core_arithmetic_le_lem_686]) (by omega)
      _ ≤ (R : ℝ) / (coreArithmeticDef_2856 h : ℝ) := by
          rw [le_div_iff₀ h_ne_zero_hyp_1776]
          linarith [hS.prop_fld_1190]
  exact hCf w 𝓔 Θ _ hS.core_arithmetic_le_lem_686 hS.prop_fld_1410 hS.prop_fld_2256 h_coeff_eq_hyp_48.2.2 h_log_hyp_262 (ConvexMeasureNs1482.tendstoDef sc 5) h_le_hyp_1724 h_le_hyp_1830 _ hR v core_arithmetic_eq_lem_15176

end ArtinDedekindLSeries.Base.CoreArithmeticNs958
