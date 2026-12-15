module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340
public import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1292

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem combinatorics_graph_prop_lem_1336 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    TensorLiouvilleNs16 (coreArithmeticDef_994 q₁ Y.y) CoreArithmeticNs3798 (10 * h_step_hyp_51048 + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc) H.step.pow_le
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) deriv_coeff_nat_deg_le_lem_6
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_hyp_1600 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_log_le_hyp_998 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_1442
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1600.le (one_le_pow₀ val_fld_5822)) H.val_fld_4388
  have h_log_hyp_500 : Real.log q₁ ≤ Real.log q := Real.log_le_log h_ne_zero_hyp_1600 h_le_hyp_2766
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ CoreArithmeticNs3798 := by
    rw [H.val_fld_872]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.log_le_fld_12 h_log_le_hyp_998 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have h_sum_mem_hyp_36 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ CoreArithmeticNs3798 :=
    le_trans (mul_le_mul_of_nonneg_left h_log_hyp_500 (Nat.cast_nonneg _)) hsum
  have h_step_hyp_35970 := core_arithmetic_prop_of_log_sum_lem (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_sum_mem_hyp_36)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := convex_measure_prop_lem_350 10 h_step_hyp_35970
  refine convex_measure_prop_lem_278 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
