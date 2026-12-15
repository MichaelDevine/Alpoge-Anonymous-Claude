module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264
public import Proofs.CoreArithmetic.CoreArithmeticNs2154Log34
public import Proofs.CoreArithmetic.CoreArithmeticNs2926CoreArithmetic3888
public import Proofs.CoreArithmetic.CoreArithmeticNs3606ArtinGaloisLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem combinatorics_graph_le_lem_1570 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem combinatorics_graph_le_lem_2444 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : MatrixLinearNs1586 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      WittSubspaceNs42 y R' D o → TensorLiouvilleNs16 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e₁) →
      coreArithmeticDef_414 (core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y) ≤
        Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + tendstoDef sc 9 := by
  obtain ⟨h_step_hyp_17068, hC⟩ := CoreArithmeticNs2926.core_arithmetic_prop_lem_3888 hH
  refine ⟨h_step_hyp_17068, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS W q q₁ _ _ _ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ e₁ Λ e h_step_hyp_32862 hD0 hD1 h_le_hyp_1724
    h_step_hyp_62336 hδ he₁ he h_le_hyp_6862 h_le_hyp_7142 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have val_fld_1524 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_12346 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) hqW
  have h_le_hyp_6600 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h_le_hyp_8788
  have h_le_hyp_1138 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h_le_hyp_2766
  have h_le_hyp_1454 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_le_hyp_1138.trans h_le_hyp_12346)
  have h_le_hyp_2022 : W ≤ N := by exact_mod_cast h_le_hyp_6600
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W h_le_hyp_1454 h_le_hyp_2022
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc3) hS.prop_fld_1952
  have h_le_hyp_918 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have hε0 : 0 < ε := hS.ε_pos
  have h_step_hyp_23916 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.card_le_lem_534 (by norm_num))
  have h_log_le_hyp_828 : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.prop_fld_2344
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := hS.prop_fld_2256
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
  have h_lt_hyp_1132 : 0 < κ := by
    rw [hS.prop_fld_498]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have prop_fld_1538 : (0 : ℝ) < Fintype.card (MatrixLinearNs1586 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_lt_hyp_1132
    positivity
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_le_hyp_918
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by linarith)
    exact h1.trans (combinatorics_graph_le_lem_1570 h_le_hyp_4388)
  set CoreArithmeticNs1070 : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with h_step_hyp_50332
  have h_step_hyp_9784 : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have h_step_hyp_14288 : CoreArithmeticNs1070 ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt h_step_hyp_9784
  have h_le_hyp_12162 : 1 ≤ CoreArithmeticNs1070 := by
    rw [h_step_hyp_50332, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ h_le_hyp_918
    have h1 : CoreArithmeticNs1070 ≤ CoreArithmeticNs1070 ^ 2 := le_self_pow₀ h_le_hyp_12162 (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_le_hyp_6188 (by linarith) (by positivity) (by linarith)
    rw [h_step_hyp_14288] at h1
    exact h1.trans (h2.trans (combinatorics_graph_le_lem_1570 h_le_hyp_4388))
  have h_step_hyp_9926 := fun α : MatrixLinearNs1586 κ m => (CoreArithmeticNs2154.core_arithmetic_le_of_log_lem_22 hS.hh hS.hη hS.val_fld_128 hε0 hS.card_le_lem_534 hS.m_pos hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212
    α.2).2.2.2 sc.n hS.combinatorics_graph_le_lem_680
  have h_step_hyp_37728 : ∀ α : MatrixLinearNs1586 κ m, sumIntegralDef sc.n ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η)
      ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η) ≤ CoreArithmeticNs1070 ^ 2 := fun α => h_step_hyp_14288 ▸ h_step_hyp_9926 α
  have hsq : Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) ≠ 0 := (Real.sqrt_pos.mpr prop_fld_1538).ne'
  have hle : Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
      (e₁ / Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have h_eq_hyp_8526 : ∀ X : towerBound → ∀ α : MatrixLinearNs1586 κ m, ZMod ((fun _ : MatrixLinearNs1586 κ m => N) α), MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← matrix_linear_exists_lem_1344 y X hX]
    exact (CoreArithmeticNs3496.core_arithmetic_le_lem_4434 h_step_hyp_32862 h_le_hyp_1724 log_height_finrank_le_lem_62).trans h_step_hyp_62336
  have h_sum_hyp_8 := CoreArithmeticNs3606.artin_galois_le_lem_3084 hS.polynomial_rings_exists_lem_300 prop_fld_1538.le hσ h_le_hyp_6862 h_le_hyp_7142
  have hsum : ∑ α : MatrixLinearNs1586 κ m, sumIntegralDef sc.n ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η)
      ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η) ≤ Fintype.card (MatrixLinearNs1586 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : MatrixLinearNs1586 κ m => sumIntegralDef sc.n
      ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η) ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => h_step_hyp_9926 α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have h_le_hyp_15132 := Real.sqrt_le_sqrt hsum
  have h_le_hyp_10602 : 0 ≤ tendstoDef sc 9 := Real.rpow_nonneg val_fld_2864.le _
  unfold coreArithmeticDef_414
  split_ifs with hX
  · have hb := ArtinGaloisNs720.convex_measure_prop_of_card_zmod_lem_54 (w := w) (sc := sc) hS.polynomial_rings_exists_lem_300 hσ h_le_hyp_12162 h_le_hyp_10760 (q := fun _ : MatrixLinearNs1586 κ m => N)
      (D := fun _ : MatrixLinearNs1586 κ m => W) (q' := fun _ : MatrixLinearNs1586 κ m => q)
      (p' := fun α : MatrixLinearNs1586 κ m => (primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η) h_step_hyp_37728
      (fun _ => le_trans (mul_le_mul_of_nonneg_left val_fld_1524 (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left val_fld_1524 (Nat.cast_nonneg _)) h_le_hyp_8788) y h_eq_hyp_8526 hζ hle absDef_164
      hX.choose_spec
    refine hb.trans ?_
    have matrix_linear_eq_lem_5150 : (e₁ / Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) + convexMeasureDef_656 sc / 2) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) =
        e₁ + convexMeasureDef_656 sc / 2 * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [matrix_linear_eq_lem_5150]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (MatrixLinearNs1586 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs102
