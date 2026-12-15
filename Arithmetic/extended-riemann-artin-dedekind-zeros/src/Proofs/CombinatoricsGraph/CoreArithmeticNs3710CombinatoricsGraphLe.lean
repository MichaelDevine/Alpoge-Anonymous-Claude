module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1292
public import Proofs.ConvexMeasure.ConvexMeasureNs1482PolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Base

theorem combinatorics_graph_le_lem_2384 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : MatrixLinearNs1586 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      WittSubspaceNs42 y R' D o → TensorLiouvilleNs16 y S Λ e →
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e₁) →
      TensorLiouvilleNs16 (ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ H W _ h_le_hyp_8788 _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ h_le_hyp_6862 _ hS _ _ _
    hMod _ _
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.core_arithmetic_le_lem_686
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := H.core_arithmetic_le_lem_686
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc) H.prop_fld_1952
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) deriv_coeff_nat_deg_le_lem_6
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_log_le_hyp_270 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_le_hyp_6600 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_prod_ne_zero_hyp_6.le (one_le_pow₀ val_fld_5822)) h_le_hyp_8788
  have h_log_le_hyp_146 : Real.log W ≤ Real.log N := Real.log_le_log h_prod_ne_zero_hyp_6 h_le_hyp_6600
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.prop_fld_2256
    have hκ : (κ : ℝ) ≤ Θ := H.prop_fld_1410
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_step_hyp_25618 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_log_le_hyp_632 : Real.log N ≤ Θ := H.exp_le_lem_612
    calc (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard h_log_le_hyp_632 h_log_le_hyp_270 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have h_step_hyp_19612 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left h_log_le_hyp_146 (Nat.cast_nonneg _)) h_step_hyp_25618
  have h_step_hyp_48954 := core_arithmetic_prop_lem_1292 hMod h_le_hyp_6862 hS
  have h_step_hyp_35970 := core_arithmetic_prop_of_log_sum_lem (q' := fun _ : MatrixLinearNs1586 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) h_step_hyp_48954
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_hyp_25618)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_hyp_19612)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := convex_measure_prop_lem_350 5 h_step_hyp_35970
  refine convex_measure_prop_lem_278 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710
