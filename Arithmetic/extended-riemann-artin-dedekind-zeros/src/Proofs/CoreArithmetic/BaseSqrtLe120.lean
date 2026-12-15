module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.ConvexMeasure.FullConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs440HelpersConvexMeasure1686
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLe1612
public import Proofs.CoreArithmetic.CoreArithmeticNs130ExpLeLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.CoreArithmetic.ConvexMeasureNs890CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

theorem sqrt_le_lem_120 (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : CoreArithmeticNs3364) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → ConvexMeasureNs1482.tendstoDef sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have h_step_hyp_61688 : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one, div_eq_mul_inv]
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    have h_lt_hyp_1728 : 0 < Θ ^ c := pow_pos h_le_hyp_6660 c
    have h_eq_hyp_4022 : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos h_lt_hyp_1728 hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by rw [h_eq_hyp_4022]; linarith)
  rw [hsplit] at h_sum_hyp_8 ⊢
  have core_arithmetic_eq_lem_15176 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem sum_le_lem_4 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (2 ^ e) ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
        Le (zmodZmodDef_238 𝓔 N (2 ^ e)) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
  obtain ⟨h_step_hyp_53090, val_fld_4420⟩ := ConvexMeasureNs440.log_le_lem_1612 hH
  obtain ⟨h_step_hyp_60790, hL2⟩ := ConvexMeasureNs440.log_le_lem_1296 hH hT
  refine ⟨max h_step_hyp_53090 h_step_hyp_60790, fun ce hce LinearRecurrenceNs138 cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := val_fld_4420 ce (le_trans (le_max_left _ _) hce) LinearRecurrenceNs138
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := ConvexMeasureNs890.log_le_lem_356 hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := sqrt_le_lem_120 A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 hE e deriv_coeff_nat_deg_le_lem_6 hlo mvpoly_poly_ideal_exists_lem_42 J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.prop_fld_194) hS.prime_val_lt_lem_2.inj_le_lem_42)).le
  have h_lt_hyp_970 : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_hyp_6228 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_7774 : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_hyp_108 : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_eq_hyp_1426 : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have h_step_hyp_17040 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.core_arithmetic_le_lem_686])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) h_step_hyp_17040) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.val_fld_128]
  obtain ⟨h_step_hyp_9926, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ h_le_hyp_7774 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS _ hi₀ e mvpoly_poly_ideal_exists_lem_42
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.core_arithmetic_le_lem_686])) hS.prop_fld_1952
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_2120 : (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) deriv_coeff_nat_deg_le_lem_6
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ val_fld_5822 h_eq_hyp_1426
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have ArtinGaloisNs1838 := hc₁ B x w sc h η ε Θ m κ kl val_fld_1420 N R (hS.mono hx le_rfl h_lt_hyp_970) e q hlo mvpoly_poly_ideal_exists_lem_42 hq₁ hq₂
    (fun _ => Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 _ val_fld_1420)
      fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ val_fld_1420 then m else 0)
    (fun _ => h_step_hyp_9926) (fun _ => J₀) 𝓔 hE h_step_hyp_2120
  have L2 := hc₂ B x w sc h η ε Θ m κ kl val_fld_1420 N R (hS.mono hx le_rfl h_le_hyp_6228) _ le_rfl hi₀ e q hlo mvpoly_poly_ideal_exists_lem_42 hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.prop_fld_498]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (MatrixLinearNs1586 κ m) := by
    have : 0 < Fintype.card (MatrixLinearNs1586 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_472 (convex_measure_prop_lem_1688 ArtinGaloisNs1838 (5 * m)) L2) (hc₄ _ h_ne_zero_hyp_108 sc Θ _ hS.core_arithmetic_le_lem_686 hS.prop_fld_1952 hcard)

end ArtinDedekindLSeries.Base
