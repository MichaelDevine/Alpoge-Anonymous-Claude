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
public import Proofs.CoreArithmetic.CoreArithmeticNs1032LogLe170

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

private theorem core_arithmetic_le_lem_1874 {n val_fld_2586 h_le_hyp_13528 idealNormIdealDiscrDef_2 h_log_hyp_48 c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ h_le_hyp_13528) (h_mem_hyp_1054 : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (h_le_hyp_2026 : c * h_le_hyp_13528 ≤ idealNormIdealDiscrDef_2) (h_ne_zero_hyp_118 : idealNormIdealDiscrDef_2 ≤ h_log_hyp_48) (hlo : 3 * n * val_fld_2586 ≤ h_log_hyp_48) : (n + 2) * val_fld_2586 + cS * h_le_hyp_13528 ≤ h_log_hyp_48 := by
  have h1 : 3 * cS * h_le_hyp_13528 ≤ c * h_le_hyp_13528 := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * h_le_hyp_13528 := mul_nonneg h_mem_hyp_1054 hT
  rcases le_or_gt 0 val_fld_2586 with hY | hY
  · have h3 : (n + 2) * val_fld_2586 ≤ 2 * n * val_fld_2586 := by nlinarith
    nlinarith
  · have h3 : (n + 2) * val_fld_2586 ≤ 0 := by nlinarith
    nlinarith

private theorem core_arithmetic_prop_of_log_lem_28 {η : ℝ} (hη : 0 < η) {m i kl val_fld_1420 : ℕ} (hm : 1 ≤ m) (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) :
    (coreArithmeticDef_2620 η m i).ConvexMeasureSitesNs2 m (-(kl : ℤ)) val_fld_1420 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · intro j j' hjj'
    simp only [coreArithmeticDef_2620]
    split_ifs
    · simp only [CoreArithmeticNs130.artinGaloisDef_26]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [coreArithmeticDef_2620]
    split_ifs
    · simp only [CoreArithmeticNs130.artinGaloisDef_26]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [coreArithmeticDef_2620]
    split_ifs
    · simp only [CoreArithmeticNs130.artinGaloisDef_26]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : CoreArithmeticNs130.IsExpLePred24 η k := by
      by_contra hk
      exact coeff_ne_zero_of_val_lem (by simp [coreArithmeticDef_2620, hk])
    obtain ⟨h1, h2⟩ := hb
    have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ k := by
      by_contra hk
      have schemes_curves_mem_lem_272 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) core_arithmetic_exists_lem_758, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have core_arithmetic_eq_lem_23628 : Real.log 2 / η ≤ (val_fld_1420 : ℝ) := by rw [h_ne_hyp_194]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (val_fld_1420 : ℝ) := by linarith
    exact_mod_cast h7


theorem core_arithmetic_le_lem_6326 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) (core_arithmetic_prop_of_inj_lem 1 (fun _ : MatrixLinearNs1586 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + tendstoDef sc 2) := by
  obtain ⟨h_step_hyp_40480, hS⟩ := CoreArithmeticNs3710.CoreArithmeticNs1032.log_le_lem_170 hH
  refine ⟨h_step_hyp_40480, fun ce hce => ?_⟩
  obtain ⟨cS, h_step_hyp_9946, hsup⟩ := hS ce hce
  refine ⟨1, max (max h_step_hyp_9946 (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hSt W q q₁ _ _ _ h_le_hyp_8788 hqW h_le_hyp_2766 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    val_fld_4958 polynomial_rings_le_lem_644 _ _ h_step_hyp_46372 _
  have h_ideal_hyp_58 := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl val_fld_1420
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_mem_hyp_1054 : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hSt.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc3) hSt.prop_fld_1952
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) deriv_coeff_nat_deg_le_lem_6
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have h_le_hyp_13608 : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact deriv_coeff_nat_deg_le_lem_6
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ h_le_hyp_10286) h_le_hyp_13608
  have h_sum_hyp_338 : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ h_le_hyp_10286 (by norm_num))) h_le_hyp_13608
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hSt.prime_val_lt_lem_2.prop_fld_1688
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)) hSt.log_le_fld_6
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_le_hyp_2042 : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.prop_fld_1410
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.prop_fld_2256; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have h_mem_hyp_3974 : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.exp_le_lem_612
    linarith
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_dvd_hyp_110 : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) polynomial_rings_eq_lem_1442
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010
    linarith
  have h_le_hyp_4490 : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.card_le_lem_534
      linarith
    have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.prop_fld_498]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.convex_measure_le_lem_1188
  have h_log_le_hyp_632 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have val_fld_4070 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h_le_hyp_4490
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_le_hyp_4490
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.prop_fld_194
  refine ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_54 hSt.polynomial_rings_exists_lem_300 hσ hUT (fun _ => h_dvd_hyp_110) (fun _ => h_mem_hyp_3974) y ?_ h_step_hyp_46372
  intro Q _ hQ h_eq_hyp_6570 α
  have h_step_hyp_19758 := hQ α
  obtain ⟨hlo, hhi⟩ := h_eq_hyp_6570 α
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have h_ne_zero_hyp_118 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h_step_hyp_19758
  have h_log_hyp_64 : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) h_le_hyp_4490) h_ne_zero_hyp_118
  have h_mem_hyp_1532 : (3 * cS : ℝ) ≤ c := by exact_mod_cast h_mem_hyp_1054
  refine (h_ideal_hyp_58 (coreArithmeticDef_2620 η m α.2) (core_arithmetic_prop_of_log_lem_28 hSt.hη hSt.m_pos hSt.log_eq_fld_2)).1 (Q α) ?_ (by linarith)
  exact core_arithmetic_le_lem_1874 hn2 h_log_le_hyp_614 (Nat.cast_nonneg _) h_mem_hyp_1532 h_log_le_hyp_632 h_log_hyp_64 hlo

end ArtinDedekindLSeries.Base.CoreArithmeticNs102
