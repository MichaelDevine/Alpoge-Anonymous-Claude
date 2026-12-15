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
public import Proofs.CoreArithmetic.CoreArithmeticNs2926CoreArithmetic3888
public import Proofs.CoreArithmetic.CoreArithmeticNs2268CoreArithmeticNonempty
public import Proofs.CoreArithmetic.CoreArithmeticNs486SqrtLe36
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem core_arithmetic_le_lem_6008 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ₁ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc q₁ ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ₁ α)) →
        Le IsZmodZmodEqPred20 (core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988) (e₁ + e + tendstoDef sc 9) := by
  obtain ⟨h_step_hyp_35916, hC⟩ := CoreArithmeticNs2926.core_arithmetic_prop_lem_3888 hH
  obtain ⟨h_step_hyp_19470, hF⟩ := CoreArithmeticNs2268.core_arithmetic_nonempty_of_log_lem_2 hH
  refine ⟨max h_step_hyp_35916 h_step_hyp_19470, fun ce hce => ?_⟩
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max mvpoly_poly_coeff_le_lem_92 cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS W q q₁ _ _ _ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ e₁ Λ e h_step_hyp_32862 hD0 hD1 h_le_hyp_1724
    h_step_hyp_62336 hδ he₁ he h_le_hyp_6862 h_le_hyp_7142 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 hcell ζ₁ hζ₁
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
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
  obtain ⟨ζ, hζ⟩ := hC C c h_eq_zero_hyp_128 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W h_le_hyp_1454 h_le_hyp_2022
  obtain ⟨Q, h_step_hyp_48448, h_le_hyp_7042, h_step_hyp_55370, matrix_eq_zero_lem_168⟩ := hF C c hcF B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W h_le_hyp_6600
  haveI : NeZero Q := h_step_hyp_48448
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc3) hS.prop_fld_1952
  have h_le_hyp_918 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := hS.prop_fld_2256
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
  have h_lt_hyp_1132 : 0 < κ := by
    rw [hS.prop_fld_498]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have prop_fld_1538 : (0 : ℝ) < Fintype.card (MatrixLinearNs1586 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_lt_hyp_1132
    positivity
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_le_hyp_918
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_val_hyp_138 := convex_measure_prop_of_card_zmod_lem_32 (q' := fun _ : MatrixLinearNs1586 κ m => q) (q₁' := fun _ : MatrixLinearNs1586 κ m => q₁) y
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (hcell ζ hζ) absDef_164 hS.polynomial_rings_exists_lem_300 hσ (fun _ => h_le_hyp_8788) (fun _ => h_le_hyp_2766)
    (fun _ => le_trans h_le_hyp_2766 h_le_hyp_12346)
  have h_le_hyp_978 : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left val_fld_1524 (Nat.cast_nonneg _)) (le_trans h_le_hyp_2766 h_le_hyp_12346)
  have h_step_hyp_47996 := convex_measure_prop_of_log_card_lem_70 (q := fun _ : MatrixLinearNs1586 κ m => W) (q' := fun _ : MatrixLinearNs1586 κ m => q₁)
    (Q := fun _ : MatrixLinearNs1586 κ m => Q) (a := fun α : MatrixLinearNs1586 κ m => (primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η)
    (fun _ => h_le_hyp_978) (fun _ => h_le_hyp_7042) (fun _ => h_step_hyp_55370) hS.polynomial_rings_exists_lem_300 hσ (fun α => (matrix_eq_zero_lem_168 α).some) hζ hζ₁
  have h3 := convex_measure_prop_lem_1752 h_val_hyp_138 h_step_hyp_47996
  have h_sum_hyp_8 := CoreArithmeticNs486.sqrt_le_lem_36 hS.polynomial_rings_exists_lem_300 prop_fld_1538.le hσ h_le_hyp_6862 h_le_hyp_7142
  exact polynomial_rings_prop_lem_1776 h3 (by linarith)

end ArtinDedekindLSeries.Base.CoreArithmeticNs102
