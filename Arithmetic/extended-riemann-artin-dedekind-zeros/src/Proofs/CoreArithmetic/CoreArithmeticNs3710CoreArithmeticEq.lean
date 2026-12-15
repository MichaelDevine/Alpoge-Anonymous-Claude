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
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs756CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1032LogLe170
public import Proofs.CoreArithmetic.CoreArithmeticNs2486LogExpLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Base

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_1588 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (5 * e₁ + 5 * e + tendstoDef sc 9) := by
  obtain ⟨h_step_hyp_53090, hC⟩ := CoreArithmeticNs1032.log_le_lem_170 hH
  refine ⟨h_step_hyp_53090, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c h_step_hyp_31332 hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hSt W _ h_le_hyp_8788 h_le_hyp_3238 y R' D o U δ e₁ S Λ e h_step_hyp_49340 h_step_hyp_51376 h_step_hyp_24232 h_step_hyp_45704 _ho h_le_hyp_13144 h_step_hyp_55582
    h_step_hyp_26352 h_le_hyp_6862 hΛ hS h_step_hyp_21964 h_step_hyp_39204 h_step_hyp_50 absDef_164 h_step_hyp_1372 hle ζ h_step_hyp_62046
  classical
  have hT := hSt.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_4388 : 100 ≤ Θ := hSt.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.prop_fld_1952
    simpa using CoreArithmeticNs2486.convex_measure_le_lem_1492 (pow_nonneg h_le_hyp_6660 3) val_fld_2864.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have h_step_hyp_61424 : 0 ≤ X := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_6560 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_10048 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_11020 : Θ ≤ X := by linarith
  have h_le_hyp_9488 : 100 ≤ X := by linarith
  have h_le_hyp_470 : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add val_fld_2864]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_eq_hyp_2772 : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_9488 h_step_hyp_61424
    linarith
  have prop_fld_1586 : Θ ≤ sc.T / 4 := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hSt.prime_val_lt_lem_2.prop_fld_1688
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)
    linarith [hSt.log_le_fld_6]
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hε0 : 0 < ε := hSt.ε_pos
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_lt_hyp_2198 : (0 : ℝ) < sc.T ^ 10 := pow_pos val_fld_2864 10
  have h_le_hyp_8722 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_prod_ne_zero_hyp_6.le h_ne_zero_hyp_2010) h_le_hyp_8788
  have h_log_le_hyp_146 : Real.log W ≤ Θ := le_trans (Real.log_le_log h_prod_ne_zero_hyp_6 h_le_hyp_8722) hSt.exp_le_lem_612
  have h_log_le_hyp_650 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by simp [MatrixLinearNs1586]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660
      linarith [hSt.prop_fld_2256]
    have := mul_le_mul hSt.prop_fld_1410 hm1 (by positivity) h_le_hyp_6660
    linarith
  have hs : Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) h_step_hyp_61424
          linarith)
      _ = X := Real.sqrt_sq h_step_hyp_61424
  have h_norm_lt_hyp_22 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.card_le_lem_534]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_norm_lt_hyp_22) (one_le_pow₀ val_fld_5822)
  have prop_fld_1538 : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have h_le_hyp_14344 : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) prop_fld_1538) h_le_hyp_3238
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h_step_hyp_20182 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ val_fld_5822 (by omega)
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have log_height_le_lem_26 : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_lt_hyp_2198]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg prop_fld_1538 (pow_nonneg val_fld_2864.le _)) h_lt_hyp_2198.le
    have := mul_le_mul_of_nonneg_left (le_trans val_fld_6406 h_step_hyp_20182) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := h_le_hyp_3238
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have h_le_hyp_7918 : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have h_lt_hyp_472 : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨h_lt_hyp_472.ne'⟩
  have h_le_hyp_9220 : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg h_prod_ne_zero_hyp_6.le h_lt_hyp_2198.le)
    rwa [le_div_iff₀ h_lt_hyp_2198] at this
  have h_le_hyp_2084 : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h_le_hyp_9220
  have h_log_le_hyp_222 : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast h_lt_hyp_472) h_le_hyp_2084) h_log_le_hyp_650
  have h_le_hyp_8506 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) h_le_hyp_9220
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have h_step_hyp_44846 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_le_hyp_4316 : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left h_log_height_hyp_12 h_step_hyp_44846
    have h1 := hSt.log_le_fld_36
    have h2 := hSt.log_le_fld_52
    rw [hlo]
    linarith
  have h_le_hyp_9236 : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.prop_fld_1402
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast h_step_hyp_31332
    push_cast at h2
    linarith
  have h_log_le_hyp_100 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, h_lt_hyp_742, h_step_hyp_20778, h_log_le_hyp_132⟩ :=
    CoreArithmeticNs2486.log_exp_le_lem_122 (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨h_lt_hyp_742.ne'⟩
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast h_lt_hyp_742
  have h_le_hyp_12914 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_hyp_20778
  have h_log_le_hyp_484 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_hyp_20778
  have h_le_hyp_7042 : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos h_prod_ne_zero_hyp_6 h_lt_hyp_2198) h_ne_zero_hyp_604, Real.log_mul h_prod_ne_zero_hyp_6.ne' h_lt_hyp_2198.ne', Real.log_pow]
    push_cast
    linarith
  have h_le_hyp_12804 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg h_step_hyp_44846 h_le_hyp_6660
  have h_le_hyp_14926 : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_hyp_9236 h_le_hyp_6660
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_step_hyp_55370 : Real.log Q ≤ X := by linarith
  have h_log_le_hyp_394 : Real.log Q ≤ sc.T / 4 := le_trans h_step_hyp_55370 h_eq_hyp_2772
  have h_log_le_hyp_58 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, h_step_hyp_11076, h_lt_hyp_2098, h_le_hyp_14644⟩ :=
    CoreArithmeticNs2486.log_exp_le_lem_122 (Real.log Q + 10 * Real.log sc.T) (add_nonneg h_log_le_hyp_58 (mul_nonneg (by norm_num) h_log_le_hyp_614))
  have : NeZero Q₂ := ⟨h_step_hyp_11076.ne'⟩
  have h_lt_hyp_440 : (0 : ℝ) < Q₂ := by exact_mod_cast h_step_hyp_11076
  have h_le_hyp_12978 : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos h_ne_zero_hyp_604 h_lt_hyp_2198) h_lt_hyp_440, Real.log_mul h_ne_zero_hyp_604.ne' h_lt_hyp_2198.ne', Real.log_pow]
    push_cast
    linarith
  have h_log_le_hyp_482 : Real.log Q₂ ≤ X := by linarith
  have h_log_le_hyp_1082 : lo ≤ Real.log Q₂ := by linarith
  have h_log_le_hyp_1208 : Real.log Q₂ ≤ sc.T / 4 := le_trans h_log_le_hyp_482 h_eq_hyp_2772
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : MatrixLinearNs1586 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.ConvexMeasureNs1206 sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : ZmodLogZmodStruct w sc q b, AbsZmodStruct2 ζ' := by
    intro f core_arithmetic_eq_zero_lem_46 hmono h_val_hyp_138 α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl val_fld_1420 N R hSt _
      (ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756.convex_measure_eq_of_mono_lem_22 (CoreArithmeticNs2486.abs_eq_zero_lem_94 kl val_fld_1420 m α.2) f core_arithmetic_eq_zero_lem_46 hmono h_val_hyp_138)
    rw [ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756.core_arithmetic_eq_lem_19516 _ f core_arithmetic_eq_zero_lem_46] at hP
    exact hP
  have h_eq_hyp_7750 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have h_le_hyp_1738 : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_step_hyp_25484 : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_le_hyp_14014 : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have h_step_hyp_20874 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have coreArithmeticDef_2880 := fun α : MatrixLinearNs1586 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η) rfl
  have h_eq_hyp_1780 := fun α : MatrixLinearNs1586 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5)) rfl
  have h_step_hyp_43032 := fun α : MatrixLinearNs1586 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ - 1 / 5) rfl
  have h_eq_hyp_6860 := fun α : MatrixLinearNs1586 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => h_eq_hyp_7750 hab _)
    (fun t ht => le_trans (h_eq_hyp_7750 ht _) h_le_hyp_1738) α ((1 / 2 : ℝ≥0) • (IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η)
    (by funext j μ; rfl)
  have h_step_hyp_21120 := fun α : MatrixLinearNs1586 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => h_eq_hyp_7750 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (h_eq_hyp_7750 (add_le_add ht ((min_le_left _ _).trans ht)) _) h_step_hyp_25484) α
    ((1 / 2 : ℝ≥0) • ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η +
      fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have h_step_hyp_13896 := fun α : MatrixLinearNs1586 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => h_eq_hyp_7750 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (h_eq_hyp_7750 (add_le_add ht (tsub_le_self.trans ht)) _) h_step_hyp_25484) α
    ((1 / 2 : ℝ≥0) • ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η +
      fun m' μ => (IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have witt_subspace_le_lem_560 := fun α : MatrixLinearNs1586 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => h_eq_hyp_7750 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (h_eq_hyp_7750 (min_le_right _ _) _) h_le_hyp_14014) α
    ((5 : ℝ≥0) • fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have h_eq_hyp_960 := fun α : MatrixLinearNs1586 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => h_eq_hyp_7750 (add_le_add (min_le_min_right _ hab)
      (h_eq_hyp_7750 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (h_eq_hyp_7750 (add_le_add (min_le_right _ _)
      (h_eq_hyp_7750 (min_le_right _ _) _)) _) h_step_hyp_20874) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose h_step_hyp_46276 h_step_hyp_45898 using fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2880 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α : MatrixLinearNs1586 κ m => (h_eq_hyp_1780 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α : MatrixLinearNs1586 κ m => (h_step_hyp_43032 α).2 W₁ h_le_hyp_7918 h_log_le_hyp_222
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α : MatrixLinearNs1586 κ m => (h_step_hyp_43032 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α : MatrixLinearNs1586 κ m => (h_eq_hyp_6860 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α : MatrixLinearNs1586 κ m => (h_step_hyp_21120 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α : MatrixLinearNs1586 κ m => (h_step_hyp_13896 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_3740 h_step_hyp_55596 using fun α : MatrixLinearNs1586 κ m => (h_eq_hyp_960 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  choose h_step_hyp_25722 h_step_hyp_41412 using fun α : MatrixLinearNs1586 κ m => (witt_subspace_le_lem_560 α).2 W h_le_hyp_14344 h_log_le_hyp_650
  have h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.artin_galois_le_lem_1846])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_46276 α).toConvexMeasureNs1988) e₁ := hle h_step_hyp_46276 h_step_hyp_45898
  have h2 := ConvexMeasureNs1482.convex_measure_prop_of_card_zmod_lem_6 (q' := fun _ : MatrixLinearNs1586 κ m => W) (q₁' := fun _ : MatrixLinearNs1586 κ m => W₁) (1 / 5) y
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_46276 α).toConvexMeasureNs1988) h1 absDef_164 hT hσ (fun _ => h_le_hyp_8788) (fun _ => h_le_hyp_9220) (fun _ => h_le_hyp_9220)
  have h3 := ConvexMeasureNs1482.card_le_lem_582 (q := fun _ : MatrixLinearNs1586 κ m => W) (q' := fun _ : MatrixLinearNs1586 κ m => W₁) (Q := fun _ : MatrixLinearNs1586 κ m => Q)
    (a := fun α => (IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η) (θ := 1 / 5) h_ne_zero_hyp_2022 hθ hT hσ h_step_hyp_46276 h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 h_step_hyp_45898 h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496
    h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 (fun _ => h_le_hyp_8506) (fun _ => h_le_hyp_7042) (fun _ => h_step_hyp_55370)
    (fun α => ⟨(coreArithmeticDef_2880 α).1 Q h_le_hyp_12914 h_log_le_hyp_394, (h_eq_hyp_1780 α).1 Q h_le_hyp_12914 h_log_le_hyp_394, (h_step_hyp_43032 α).1 Q h_le_hyp_12914 h_log_le_hyp_394⟩)
    (fun α => ⟨(h_eq_hyp_6860 α).1 Q h_le_hyp_12914 h_log_le_hyp_394, (h_step_hyp_21120 α).1 Q h_le_hyp_12914 h_log_le_hyp_394, (h_step_hyp_13896 α).1 Q h_le_hyp_12914 h_log_le_hyp_394⟩)
    (fun _ => Q₂) (fun _ => h_le_hyp_12978) (fun _ => h_log_le_hyp_482) (fun α => (h_eq_hyp_1780 α).1 Q₂ h_log_le_hyp_1082 h_log_le_hyp_1208)
  have h4 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h2 h3
  have h5 := PolynomialRingsNs52.convex_measure_eq_lem_1682 h4 5
  have core_arithmetic_eq_lem_23628 : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul 5 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_25722 α).toConvexMeasureNs1988)
      (Real.sqrt (∑ _α : MatrixLinearNs1586 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * tendstoDef sc 2) ^ 2)) :=
    ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756.card_eq_lem_188 5 fun α =>
      ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 5 h_le_hyp_7042 h_step_hyp_55370 hT ((h_eq_hyp_1780 α).1 Q h_le_hyp_12914 h_log_le_hyp_394).some ((witt_subspace_le_lem_560 α).1 Q h_le_hyp_12914 h_log_le_hyp_394).some
        ((h_eq_hyp_960 α).1 Q h_le_hyp_12914 h_log_le_hyp_394).some (h_step_hyp_55596 α) (h_step_hyp_7920 α) (h_step_hyp_41412 α)
  have h7 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h5 core_arithmetic_eq_lem_23628
  have h_step_hyp_8406 : ∀ α : MatrixLinearNs1586 κ m, (primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η =
      (5 : ℝ≥0) • fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show AbelianHeightsNs136.convex_measure_eq_lem_2594 _ h η j μ = 5 * min (AbelianHeightsNs136.convex_measure_eq_lem_2594 _ h η j μ) (1 / 5)
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · rw [CoreArithmeticNs2486.core_arithmetic_eq_lem_19204, (core_arithmetic_le_of_log_lem_18 kl val_fld_1420 hSt.m_pos hSt.log_eq_fld_2 α.2 j _).2]
    · simp
  have key : ∀ (b : MatrixLinearNs1586 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5)) →
      ∀ h_step_hyp_14742 : ∀ α, ZmodLogZmodStruct w sc W (b α),
      Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_14742 α).toConvexMeasureNs1988)
        (5 * e₁ + 5 * e + tendstoDef sc 9) := by
    intro b hb h_step_hyp_14742
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η m' μ) (1 / 5) :=
      funext hb
    have h_dvd_hyp_98 : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_25722 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_14742 α).toConvexMeasureNs1988)
        (Real.sqrt (∑ _α : MatrixLinearNs1586 κ m, (2 / sc.T) ^ 2)) :=
      MatrixLinearExpansionNs.coreArithmeticDef_34 fun α => ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 h_le_hyp_7042 h_step_hyp_55370 ((witt_subspace_le_lem_560 α).1 Q h_le_hyp_12914 h_log_le_hyp_394).some (h_step_hyp_25722 α) (h_step_hyp_14742 α)
    have h_eq_hyp_32 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h7 h_dvd_hyp_98
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_eq_hyp_32 ?_
    have h_lt_hyp_302 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864.le _
    rw [ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756.sqrt_card_sum_eq_lem_2 (mul_nonneg (by positivity) h_lt_hyp_302),
      ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038.CombinatoricsGraphNs756.sqrt_card_sum_eq_lem_2 (div_nonneg (by norm_num) val_fld_2864.le)]
    have hr := CoreArithmeticNs2486.core_arithmetic_le_lem_5586 val_fld_5822 h_le_hyp_9488 (Real.sqrt_nonneg _) hs hΛ hS
    have h_step_hyp_23150 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [h_step_hyp_23150]
    unfold tendstoDef
    linarith
  exact key _ h_step_hyp_8406 ζ

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710
