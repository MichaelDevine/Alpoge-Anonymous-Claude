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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem combinatorics_graph_le_lem_1244 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      WittSubspaceNs42 (core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS W q q₁ _ _ _ h_le_hyp_8788 hqW h_le_hyp_2766 hq₁ y R' D o U δ e₁ Λ e h_step_hyp_32862 hD0
    h_eq_hyp_6942 ho h_step_hyp_62336 hδ he₁ he hΛ h_le_hyp_9626 val_fld_4958 polynomial_rings_le_lem_644 log_height_finrank_le_lem_62 absDef_164 h_step_hyp_46372 mvpoly_poly_ideal_exists_lem_42
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.polynomial_rings_exists_lem_300.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_1528
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_1524
  have h_le_hyp_7904 : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_3244 : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_1952
  have h_le_hyp_7448 : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_le_hyp_6660 4)
    linarith
  have h_step_hyp_59844 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_le_hyp_3244
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_le_hyp_10286
  have h_mem_hyp_1064 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ val_fld_5822 hk
  have hh : sc.T ^ c ≤ h := hS.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hh
  have val_fld_1694 : sc.T ^ 6 ≤ h := le_trans (h_mem_hyp_1064 6 (by omega)) hh
  have h_log_hyp_368 : Real.log (h * sc.T) ≤ Θ := hS.log_le_fld_6
  have h_le_hyp_14850 : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.prime_val_lt_lem_2.prop_fld_1558
  set H := h * sc.T with h_step_hyp_47006
  have h_step_hyp_36386 : sc.T ≤ H := by rw [h_step_hyp_47006]; exact le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := le_trans val_fld_5822 h_step_hyp_36386
  have h_ne_zero_hyp_280 : 0 < H := by linarith
  have h_le_hyp_14166 : (10 : ℝ) ^ 9 ≤ H := le_trans h_le_hyp_1528 h_step_hyp_36386
  have h_le_hyp_4132 : (10 : ℝ) ≤ H := le_trans (by norm_num) h_le_hyp_14166
  have hr : ConvexMeasureStruct30 (H ^ 2) sc.T (1 / sc.T) :=
    { prop_fld_1016 := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) h_le_hyp_4132 2)
      prop_fld_2148 := h_le_hyp_1528
      prop_fld_396 := le_trans h_step_hyp_36386 (le_self_pow₀ h_le_hyp_1782 (by norm_num))
      prop_fld_560 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right val_fld_1694 (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_26740 (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [h_step_hyp_47006]; ring
      prop_fld_1112 := le_rfl
      prop_fld_2226 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
      coeff_nat_deg_sum_iff_lem := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ h_le_hyp_1782 (by omega)
          _ ≤ sc.ω.Λ := h_le_hyp_14850⟩ }
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have h_log_le_hyp_632 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have mvpoly_poly_tot_deg_le_lem_206 : Real.log (∏ _α : MatrixLinearNs1586 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
    have h_le_hyp_6188 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.prop_fld_2256]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.exp_le_lem_612 h_log_le_hyp_632 (mul_nonneg h_le_hyp_6660 (by linarith))
          exact mul_le_mul h_le_hyp_4042 h_le_hyp_6188 (by positivity) h_le_hyp_6660
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_le_hyp_6660 3)
  set s := sc.T ^ (1 / 2 : ℝ) with h_step_hyp_2560
  have hs0 : 0 ≤ s := Real.rpow_nonneg val_fld_2864.le _
  have hss : s * s = sc.T := by rw [h_step_hyp_2560, ← Real.rpow_add val_fld_2864]; norm_num
  have det_eq_lem_132 : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have h_sum_hyp_338 : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right det_eq_lem_132 hs0
    linarith
  have h_le_hyp_11502 : R' ≤ s := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log val_fld_2864 h_step_hyp_36386) h_log_hyp_368
  have h_step_hyp_17040 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' val_fld_2864.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg h_le_hyp_6660 3)
        _ = Θ ^ 4 := by ring
    have h_le_hyp_13582 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_le_hyp_10286
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact val_fld_5822
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left h_le_hyp_14166 hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right h_eq_hyp_6942 h_ne_zero_hyp_280.le
      _ = H ^ 2 := by ring
  have key := log_prop_of_prod_lem_2 hr 1 hρ (fun _ : MatrixLinearNs1586 κ m => q) hσ1 h_step_hyp_59844 mvpoly_poly_tot_deg_le_lem_206 hRT hR'' hD' log_height_finrank_le_lem_62
  refine witt_subspace_prop_lem_1006 key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have h_le_hyp_4336 : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_6660
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := h_step_hyp_59844
    have h_abs_le_hyp_42 : sc.T ^ 7 ≤ sc.T ^ c := h_mem_hyp_1064 7 (by omega)
    have core_arithmetic_eq_lem_23628 : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_eq_lem_23628
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) h_le_hyp_7904 (by norm_num)
    have h_le_hyp_5278 : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg val_fld_2864.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add val_fld_2864]
            norm_num
    linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs102
