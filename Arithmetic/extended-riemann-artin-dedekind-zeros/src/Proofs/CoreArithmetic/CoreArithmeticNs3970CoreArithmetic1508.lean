module

public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticStruct188
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3970

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

set_option maxHeartbeats 800000 in
theorem core_arithmetic_prop_lem_1508 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → AbelianHeightsNs136) (U : ℝ),
    CoreArithmeticNs436.CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (P α).convex_measure_eq_lem_2594 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : AbelianHeightsNs16 w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = convexMeasureDef_450 N s.y ∧
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun p : Fin N × τ => (P p.2).convex_measure_eq_lem_2594 h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, MatrixLinearNs2814⟩ := CoreArithmeticNs2200.log_card_le_lem_4
  obtain ⟨h_step_hyp_24850, IsCombinatoricsGraphPropPred20⟩ := CoreArithmeticNs436.log_exists_lem_58 0
  obtain ⟨h_step_hyp_40480, ArtinGaloisNs2080⟩ := CoreArithmeticNs2200.log_exp_le_lem_186 hH
  refine ⟨max (max h_step_hyp_24850 h_step_hyp_40480) cm, fun ce hce => ?_⟩
  obtain ⟨matrixDef_284, h_step_hyp_4940⟩ := IsCombinatoricsGraphPropPred20 ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, h_step_hyp_30044⟩ := ArtinGaloisNs2080 ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have h_card_ne_zero_hyp : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max matrixDef_284 cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : matrixDef_284 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have h_mem_hyp_1054 : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have h_le_hyp_15204 : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_eq_hyp_3928 h_step_hyp_14068 h_step_hyp_12692 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 prop_fld_1244 hU s h_step_hyp_52972
  have hst := hN.step
  have artin_galois_eq_lem_7136 := hN.prime_val_lt_lem_2
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_50880 : 0 < η := hst.coeff_eq_lem_930
  have h_le_hyp_12562 : η ≤ 1 / 10000 := hst.convex_measure_le_lem_2342
  have h_abs_le_hyp_42 : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have hh : sc.T ^ c ≤ h := artin_galois_eq_lem_7136.prop_fld_1688
  have h_le_hyp_3396 : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_step_hyp_26740 : 1 ≤ h := by linarith
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_5430 : sc.T ≤ h * sc.T := by nlinarith
  have h_le_hyp_10860 : h ≤ h * sc.T := by nlinarith
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by linarith
  have h_le_hyp_9990 : 0 < h * sc.T := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_852 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 h_le_hyp_5430
  have h_log_hyp_554 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have h_lt_hyp_1494 : Real.log sc.T ≤ Θ := h_log_le_hyp_852.trans h_log_hyp_554
  have h_le_hyp_9384 : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := artin_galois_eq_lem_7136.convex_measure_le_lem_1784
    have h2 := CoreArithmeticNs3364.combinatorics_graph_le_lem_1604 sc
    linarith
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_log_le_hyp_964 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_log_le_hyp_500 : 2 ≤ Real.log sc.Y := h_log_le_hyp_964.trans (Real.log_le_log val_fld_2864 hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.prop_fld_2204
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.combinatorics_graph_le_lem_680
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_finrank_le_hyp : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.log_fld
  have h_mem_hyp_1532 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_hyp_1054
  have h_log_le_hyp_850 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul h_mem_hyp_1532 h_log_le_hyp_852 h_le_hyp_4022 (Nat.cast_nonneg c)
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.coreArithmeticDef_1150
  have h_log_le_hyp_878 : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_log_le_hyp_500 core_arithmetic_le_lem_1142
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_15204).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_le_hyp_6660 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg h_le_hyp_6660 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
  have h_ne_zero_hyp_1336 : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_6192 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1336 (Real.sqrt_nonneg sc.T)
    linarith
  have h_le_hyp_2356 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_2042 : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_2356 h_le_hyp_6660
    linarith
  have h_le_hyp_10048 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_mvpoly_poly_eq_hyp_2 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_eq_hyp_6070 : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg h_le_hyp_6660 _)
    linarith
  have h_le_hyp_7652 : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_6660
  have h_card_le_hyp_268 : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have h_step_hyp_25610 : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h_card_le_hyp_268 h_le_hyp_6660
    have h2 := mul_le_mul_of_nonneg_left h_le_hyp_4388 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have h_step_hyp_59844 : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have h_le_hyp_5418 : Θ ^ 25 ≤ (N : ℝ) := hN.convex_measure_le_lem_1188
  have h_le_hyp_5234 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ h_le_hyp_10286
  have hN1 : (1 : ℝ) ≤ N := h_le_hyp_5234.trans h_le_hyp_5418
  have h_eq_hyp_562 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_hyp_44056 : (N : ℝ) ≤ sc.T := hN.exp_le_lem_612.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have h_le_hyp_10300 : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ h_step_hyp_14068 h_step_hyp_12692 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    linarith
  have val_fld_5458 : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 5
  have h_le_hyp_1054 : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_800 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have h_le_hyp_12598 : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_800 h_le_hyp_9990.le
    nlinarith
  have h_mem_hyp_3828 : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans h_le_hyp_12598
  have h_le_hyp_4440 : η⁻¹ ≤ Θ := hst.eta
  have matrix_linear_eq_lem_5150 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_12562 h3.le]
  have h_log_le_hyp_496 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_le_hyp_30 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have schemes_curves_mem_lem_272 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [TensorLiouvilleNs168.logDef_38]; exact Int.ceil_lt_add_one _
  have h_le_hyp_3308 : Real.log 1.8 / η ≤ ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) := by rw [TensorLiouvilleNs168.logDef_38]; exact Int.le_ceil _
  have h_eq_hyp_3694 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right schemes_curves_mem_lem_272 h_step_hyp_50880
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_le_hyp_496 h_step_hyp_50880) h_le_hyp_3308
  have h_le_hyp_2536 : (0 : ℤ) ≤ TensorLiouvilleNs168.logDef_38 η := by
    have : (0 : ℤ) < TensorLiouvilleNs168.logDef_38 η := by exact_mod_cast h_lt_hyp_660
    omega
  have h_exp_hyp_114 : Real.exp (((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_eq_hyp_3694
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_hyp_464 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_hyp_50880.le) (by linarith)
    linarith
  obtain ⟨polynomial_rings_exists_lem_300, -, -, rat⟩ := h_step_hyp_4940 c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U infPlaceFinPlaceDiscrDef h_step_hyp_50880 (by linarith) hN
  have h_mem_hyp_1610 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have h_log_le_hyp_138 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have h_le_hyp_15190 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_hyp_8378 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := h_le_hyp_15190.trans h_step_hyp_6192
  have sup := h_step_hyp_30044 c h_mem_hyp_1054 B x w sc h η m 0 (TensorLiouvilleNs168.logDef_38 η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) artin_galois_eq_lem_7136 polynomial_rings_exists_lem_300 h_step_hyp_50880 (by linarith) h_le_hyp_2536
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact artin_galois_eq_lem_7136.prop_fld_1580)
    (h_exp_hyp_114.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo h_le_hyp_8378
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.prop_fld_1882 α₀
  have h_finrank_log_le_hyp_2 : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos h_mem_hyp_2608 _) (pow_pos h_le_hyp_9990 _)) hE
    rw [Real.log_mul (pow_pos h_mem_hyp_2608 _).ne' (pow_pos h_le_hyp_9990 _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_dvd_hyp_100 : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' h_log_le_hyp_138).trans (mul_le_mul_of_nonneg_left h_mem_hyp_1610 core_arithmetic_le_lem_1142)
  have h_log_le_hyp_308 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.log_le_fld_84
  have h_eq_hyp_2054 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.combinatorics_graph_le_lem_2790
  have matrix_linear_eq_zero_lem_1192 : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [artin_galois_eq_lem_7136.polynomial_rings_iff_lem_178]; exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_card_ne_zero_hyp)
  have h_step_hyp_16176 : coreArithmeticDef_414 s.y ≤ R + o + 1 := (CoreArithmeticNs3496.core_arithmetic_le_lem_4434 h_step_hyp_14068 h_le_hyp_1724 s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have h_log_le_hyp_304 : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left h_lt_hyp_1494 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', h_exists_hyp_414, hab⟩ := MatrixLinearNs2814 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := TensorLiouvilleNs168.logDef_38 η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (h_step_hyp_30626 := 1 / sc.T) N
    (ν := R + o + 1) polynomial_rings_exists_lem_300 matrix_linear_eq_zero_lem_1192 sup hN.prop_fld_446
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) h_le_hyp_10286 h_step_hyp_25610 rat hRT h_step_hyp_59844 h_mem_hyp_3828
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    h_log_le_hyp_304 (by linarith) h_le_hyp_15190 h_eq_hyp_562 h_step_hyp_44056 h_le_hyp_12598 h_le_hyp_10300 (by linarith) hσ1 s h_step_hyp_16176
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg val_fld_2864.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg val_fld_2864.le 6)
      linarith
    linarith
  have h_le_hyp_1830 : o ≤ 1 := h_le_hyp_14604.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 h_lt_hyp_1494 h_le_hyp_4022 (by positivity)
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h_le_hyp_2356 (pow_nonneg h_le_hyp_6660 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := CoreArithmeticNs2200.AbelianHeightsNs16.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ h_step_hyp_52972
  have combinatoricsGraphDef_120 : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [combinatoricsGraphDef_120] at hab'
  refine ⟨s'', by rw [hs'', h_exists_hyp_414], ?_⟩
  rw [hs'']
  exact hab'

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs3970
