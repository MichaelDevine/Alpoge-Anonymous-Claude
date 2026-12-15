module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

structure CoreArithmeticStruct188 (ce c : ℕ) (Θ B x : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → AbelianHeightsNs136) (E : τ → ℕ) (U : ℝ) : Prop where
  prime_val_lt_lem_2 : ConvexMeasureNs1532.LogStruct46 ce c B x sc h
  n_eq : sc.n = n
  step : LogStruct c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  convex_measure_le_lem_1188 : Θ ^ 25 ≤ N
  exp_le_lem_612 : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  combinatorics_graph_le_lem_680 : (m : ℝ) ≤ n
  prop_fld_446 : ∀ α, (P α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)
  submodule_le_lem_128 : ∀ α, E α ≤ e
  prop_fld_1882 : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  log_le_fld_84 : e * Real.log 2 ≤ Θ
  prop_fld_1824 : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  log_fld : c * Real.log (h * sc.T) ≤ n
  combinatorics_graph_le_lem_2790 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace CoreArithmeticNs3890

theorem log_le_lem_1374 (sc : CoreArithmeticNs3364) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P₀ hP₀
    exact h7.trans (sc.computable_exists_lem_38 P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem convex_measure_exists_lem_230 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem core_arithmetic_prop_of_log_abs_lem_2 {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (h_le_hyp_15252 : η⁻¹ ≤ Θ) :
    (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β = h ∧
      ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).K : ℝ) ≤ Θ ∧
      Real.exp ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).K * (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).η)
        ≤ 2 := by
  set g := ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_log_le_hyp_496 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_le_hyp_30 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_ne_zero_hyp_62 : (0 : ℤ) ≤ logDef_38 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_log_le_hyp_496.le hη.le)
  have h_ne_hyp_420 : ((g.K : ℕ) : ℤ) = logDef_38 η := by
    show (((logDef_38 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_ne_zero_hyp_62, sub_zero]
  have h_le_hyp_3118 : (g.K : ℝ) = ((logDef_38 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, h_ne_hyp_420]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_le_hyp_3118]
    exact (Int.ceil_lt_add_one _).le
  have h_le_hyp_7728 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_le_hyp_9086 : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_log_le_hyp_30 h_le_hyp_15252 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have h_exp_hyp_64 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, h_le_hyp_9086, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_le_hyp_7728
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 val_fld_128
  linarith

theorem polynomial_rings_exists_lem_300 {ce c : ℕ} {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → AbelianHeightsNs136} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U) : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ h_le_hyp_10286 hc).trans deriv_coeff_nat_deg_le_lem_6)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans deriv_coeff_nat_deg_le_lem_6
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.coreArithmeticDef_1150.trans h2
  · rw [H.prime_val_lt_lem_2.polynomial_rings_iff_lem_178, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → AbelianHeightsNs136} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U) :
    ArtinDedekindLSeries.CoreArithmeticNs2922 c₀ sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) H.step.pow_le
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans H.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, h_le_hyp_9086, h_log_le_hyp_678⟩ := core_arithmetic_prop_of_log_abs_lem_2 hh hη val_fld_128 hΘ H.step.eta
  set g := ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η) with hg
  have h_cont_hyp_236 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcc)
  have h_card_lt_hyp : ConvexMeasureNs326 c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_le_hyp_9086.trans prop_fld_1586, h_log_le_hyp_678.trans (by linarith [sc.artin_galois_le_lem_1846]), ?_, ?_, ?_, H.prime_val_lt_lem_2.prop_fld_1294,
      fun Q hQ => ⟨(H.prime_val_lt_lem_2.thin Q hQ).1, (H.prime_val_lt_lem_2.thin Q hQ).2.trans ?_⟩, H.prime_val_lt_lem_2.artin_galois_le_lem_1012⟩
    · rw [H.prime_val_lt_lem_2.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
    · rw [hβ]
      exact H.prime_val_lt_lem_2.prop_fld_1580
    · rw [hβ]
      exact (pow_le_pow_right₀ val_fld_5822 hcc).trans H.prime_val_lt_lem_2.prop_fld_1688
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans H.prime_val_lt_lem_2.convex_measure_le_lem_1784
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans H.prime_val_lt_lem_2.prop_fld_1558
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨h_step_hyp_11512, h_log_hyp_74⟩ := log_le_lem_1374 sc
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_log_height_hyp_12 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.artin_galois_le_lem_1846]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.prop_fld_1882 α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.submodule_le_lem_128 α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos h_mem_hyp_2608 _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos h_mem_hyp_2608 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have h_le_hyp_13652 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_15186 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have h_norm_sum_le_hyp_6 : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨h_card_lt_hyp, by nlinarith, H.log_le_fld_84.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, h_log_le_hyp_678,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) h_norm_sum_le_hyp_6 c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.prop_fld_1824
    have h_step_hyp_21172 : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h_step_hyp_21172, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans H.prime_val_lt_lem_2.prop_fld_2206

theorem matrixDef_10 {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → AbelianHeightsNs136} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, ArtinDedekindLSeries.Frame c₀ sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).convex_measure_eq_lem_2594 h η) (fun α => 2 ^ E α) Ω := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans H.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_5430 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨h_step_hyp_11512, -⟩ := log_le_lem_1374 sc
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β = h := (core_arithmetic_prop_of_log_abs_lem_2 hh hη val_fld_128 hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ h_le_hyp_11368 (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.prop_fld_1882 α)
  have h_step_hyp_39136 : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_hyp_11368)).trans (H.prop_fld_1882 α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.artin_galois_le_lem_1846]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) h_le_hyp_5430 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 (by omega)
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := convex_measure_exists_lem_230 (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ c₀)
  have h_step_hyp_37860 : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((core_arithmetic_eq_lem_1694.trans htwo).trans (h_step_hyp_39136 α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (h_step_hyp_37860 α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem (P α) (H.prop_fld_446 α) hh hη val_fld_128).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have h_norm_lt_hyp_22 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.convex_measure_le_lem_1188
  · exact H.exp_le_lem_612.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.submodule_le_lem_128 α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 (by positivity)

theorem core_arithmetic_eq_lem_8526 {ce c : ℕ} {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → AbelianHeightsNs136} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U) : ConvexMeasureStruct30 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans H.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_5430 : sc.T ≤ h * sc.T := by nlinarith
  have h_eq_hyp_1070 : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans H.prime_val_lt_lem_2.prop_fld_1688
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (polynomial_rings_exists_lem_300 hce hc H).1
  refine ⟨?_, h_le_hyp_1528, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 val_fld_5822, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.artin_galois_le_lem_1846]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_eq_hyp_1070 (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h_mem_hyp_2814 (by omega)).trans H.prime_val_lt_lem_2.prop_fld_1558

end CoreArithmeticNs3890

theorem log_exists_lem_58 : ∀ c₀ : ℕ, ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → AbelianHeightsNs136)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50),
    CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc ∧ ArtinDedekindLSeries.CoreArithmeticNs2922 c₀ sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, ArtinDedekindLSeries.Frame c₀ sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).convex_measure_eq_lem_2594 h η) (fun α => 2 ^ E α) Ω) ∧
      ConvexMeasureStruct30 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη val_fld_128 H
  exact ⟨CoreArithmeticNs3890.polynomial_rings_exists_lem_300 (by omega) (by omega) H, CoreArithmeticNs3890.mid hh hη val_fld_128 (by omega) hc H,
    CoreArithmeticNs3890.matrixDef_10 hh hη val_fld_128 hc H, CoreArithmeticNs3890.core_arithmetic_eq_lem_8526 (by omega) (by omega) H⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
