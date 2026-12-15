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

theorem combinatorics_graph_le_lem_774 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      WittSubspaceNs42 (ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hSt W _ h_le_hyp_8788 h_cont_hyp_88 y R' D o U δ e₁ S Λ e h_le_hyp_4870 h_step_hyp_46112 hD0 h_step_hyp_27566 h_le_hyp_1724 prop_fld_1244 he₁ he0
    h_le_hyp_6862 h_le_hyp_9626 hST val_fld_4958 polynomial_rings_le_lem_644 hy hMod h_step_hyp_52972 h_step_hyp_41426
  have hs := hSt.prime_val_lt_lem_2
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_lt_hyp_556 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hSt.prop_fld_1952
  have h_prime_mem_hyp_6 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ val_fld_5822 hk).trans hs.prop_fld_1688
  have h_le_hyp_3220 : Θ ^ 10 ≤ sc.T := h_lt_hyp_556 10 (by omega)
  have h_abs_le_hyp_42 : sc.T ^ 7 ≤ h := h_prime_mem_hyp_6 7 (by omega)
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_abs_le_hyp_42
  have h_le_hyp_2020 : 0 < h := by linarith
  have h_le_hyp_2356 : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) h_le_hyp_6660; linarith
  have h_le_hyp_14926 : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660; linarith
  have h_log_hyp_348 : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := h_lt_hyp_556 5 (by omega)
    norm_num at a
    linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_lt_hyp_1728 (le_mul_of_one_le_left h_lt_hyp_1728.le h_step_hyp_26740)
    linarith [hSt.log_le_fld_6]
  have h_log_hyp_124 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.log_le_fld_6]
  have h_le_hyp_3790 : 2 * Θ ≤ sc.T := by
    have := h_lt_hyp_556 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have val_fld_3716 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have h_log_le_hyp_270 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_log_le_hyp_100 : 0 ≤ Real.log W := Real.log_nonneg val_fld_3716
  have h_le_hyp_6600 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have h_log_le_hyp_146 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) h_le_hyp_6600).trans hSt.exp_le_lem_612
  have h_eq_hyp_5894 : sc.T ≤ W := by
    have h_norm_lt_hyp_22 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.card_le_lem_534])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
    have b := mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (pow_nonneg h_lt_hyp_1728.le c)
    linarith
  have h_log_le_hyp_724 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by simp [MatrixLinearNs1586]
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.prop_fld_498]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have h_step_hyp_2780 : σ ^ 2 = (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have h_le_hyp_11494 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul h_le_hyp_2576 (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [h_step_hyp_2780, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self h_le_hyp_11494 hlt
    linarith
  have h_step_hyp_45820 : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.prop_fld_1410 (by linarith [hSt.prop_fld_2256]) (by positivity) h_le_hyp_6660
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.exp_le_lem_612]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have polynomial_rings_le_lem_1128 : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [h_step_hyp_2780, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have h_step_hyp_59844 : σ ≤ sc.T := h_step_hyp_45820.trans (h_lt_hyp_556 2 (by omega))
  have h_iff_hyp_86 : Real.log ((∏ _α : MatrixLinearNs1586 κ m, (N : ℝ)) * ∏ _α : MatrixLinearNs1586 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, h_step_hyp_2780]
    exact le_of_eq (by ring)
  have h_le_hyp_4022 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 val_fld_5822)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) h_lt_hyp_1728) (by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_hyp_59844 h_lt_hyp_1728.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul h_step_hyp_45820 (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have matrix_linear_eq_lem_12402 : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_2356 (pow_nonneg h_le_hyp_6660 3)
    have := pow_nonneg h_le_hyp_6660 3
    linarith
  have h_le_hyp_2042 : 1 ≤ Θ ^ 3 := one_le_pow₀ h_le_hyp_10286
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add h_lt_hyp_1728]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_ne_zero_hyp_1336 : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1336 hs0; linarith
  have h_le_hyp_3244 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [h_le_hyp_3220]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have val_fld_6406 : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul val_fld_5822 h_le_hyp_13692 (by norm_num) h_lt_hyp_1728.le; linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right val_fld_5822 h_lt_hyp_1728.le; linarith
  have h_le_hyp_5616 : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_26740 (sq_nonneg sc.T); linarith
  have hr : ConvexMeasureStruct30 (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ val_fld_5822, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have core_arithmetic_eq_lem_23628 : sc.T ^ 6 ≤ h := h_prime_mem_hyp_6 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
    · have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
      have h_step_hyp_32114 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_le_hyp_2020.le h_step_hyp_26740) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) h_step_hyp_32114 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 (by omega)
        _ ≤ sc.ω.Λ := hs.prop_fld_1558
  have h_le_hyp_9990 : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left h_log_hyp_348 h_le_hyp_9990
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right h_abs_le_hyp_42 h_lt_hyp_1728.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_13692 (pow_nonneg h_lt_hyp_1728.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_log_hyp_124.trans h_le_hyp_3790) (pow_nonneg h_lt_hyp_1728.le 6); linarith
  have h_le_hyp_9588 : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_prod_le_hyp_10 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_le_hyp_6170 : 0 ≤ sc.T ^ 7 := pow_nonneg h_lt_hyp_1728.le 7
  have h_le_hyp_6508 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [h_lt_hyp_556 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have h_le_hyp_4940 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h_lt_hyp_1728]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr h_lt_hyp_1728
    have := mul_le_mul_of_nonneg_left h_le_hyp_6508 this.le
    linarith
  have h_step_hyp_53286 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
  have h_le_hyp_9236 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_le_hyp_10286 hC
  have h_step_hyp_35234 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have h_step_hyp_35970 := log_prop_of_prod_lem_6 (q := fun _ : MatrixLinearNs1586 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : MatrixLinearNs1586 κ m => W) hσ1 h_step_hyp_59844 h_iff_hyp_86 h_step_hyp_35234 hR1 h_prod_le_hyp_10 hy
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := convex_measure_prop_of_zmod_lem_308 hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 h_step_hyp_35970
  refine witt_subspace_prop_lem_1006 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710
