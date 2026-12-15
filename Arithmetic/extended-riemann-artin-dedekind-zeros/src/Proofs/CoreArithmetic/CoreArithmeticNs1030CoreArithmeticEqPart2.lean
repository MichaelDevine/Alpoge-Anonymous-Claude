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
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs1030ConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs1030

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Base

theorem core_arithmetic_eq_of_mono_lem_14 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (core_arithmetic_eq_zero_lem_46 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [witt_subspace_eq_zero_lem_174 j k hj, core_arithmetic_eq_zero_lem_46], fun j k coeff_ne_zero_of_val_lem => hsupp j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp only [h0, core_arithmetic_eq_zero_lem_46]

theorem core_arithmetic_eq_lem_13826 (P : AbelianHeightsNs136) (f : ℝ≥0 → ℝ≥0) (core_arithmetic_eq_zero_lem_46 : f 0 = 0) (h η : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => f (P j k)) h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs <;> simp [core_arithmetic_eq_zero_lem_46]

theorem log_le_lem_554 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_le_hyp_1836 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have diff_on_diff_exists_lem_8 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_le_hyp_1836)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_le_hyp_1836 ht
  linarith

theorem core_arithmetic_le_lem_4016 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem core_arithmetic_le_lem_2828 {sc : CoreArithmeticNs3364} (val_fld_5822 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * ConvexMeasureNs1482.tendstoDef sc 4 + 11 * ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have matrix_linear_eq_lem_662 : ConvexMeasureNs1482.tendstoDef sc 4 = ConvexMeasureNs1482.tendstoDef sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    norm_num
  have h_step_hyp_27294 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_eq_hyp_32 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _
  have h21 : 21 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    rw [matrix_linear_eq_lem_662]
    calc 21 * (ConvexMeasureNs1482.tendstoDef sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = ConvexMeasureNs1482.tendstoDef sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_eq_hyp_32
      _ = ConvexMeasureNs1482.tendstoDef sc 9 := mul_one _
  linarith

theorem core_arithmetic_le_lem_940 (r i j : ℕ) (k : ℤ) : artinGaloisDef_26 r i j k ≤ 1 := by
  unfold artinGaloisDef_26
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem core_arithmetic_le_lem_3992 (η : ℝ) (m i j : ℕ) (k : ℤ) : coreArithmeticDef_2620 η m i j k ≤ 1 := by
  unfold coreArithmeticDef_2620
  split_ifs
  · exact core_arithmetic_le_lem_940 _ _ _ _
  · exact zero_le_one

theorem core_arithmetic_le_lem_2430 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem core_arithmetic_le_lem_5088 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem core_arithmetic_prop_lem_3046 {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (coreArithmeticDef_780 η m i).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_780, coreArithmeticDef_2620]
    split_ifs
    · unfold artinGaloisDef_26
      gcongr
    · exact le_rfl
  · simp only [coreArithmeticDef_780]
    exact core_arithmetic_le_lem_5088 (core_arithmetic_le_lem_3992 η m i j k)
  · simp only [coreArithmeticDef_780, coreArithmeticDef_2620]
    split_ifs
    · unfold artinGaloisDef_26
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : IsExpLePred24 η k := by
      by_contra hk
      apply coeff_ne_zero_of_val_lem
      simp [coreArithmeticDef_780, coreArithmeticDef_2620, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < TensorLiouvilleNs168.logDef_38 η := by
        unfold TensorLiouvilleNs168.logDef_38
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem core_arithmetic_le_lem_2170 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (coreArithmeticDef_780 η m i).convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact core_arithmetic_le_lem_5088 (core_arithmetic_le_lem_3992 η m i j _)
  · exact zero_le_one

theorem core_arithmetic_le_lem_3044 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (coreArithmeticDef_780 η m i).convex_measure_eq_lem_2594 h η j μ ≤ 1 / 5 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · exact core_arithmetic_le_lem_2430 (core_arithmetic_le_lem_3992 η m i j _)
  · exact zero_le

theorem core_arithmetic_eq_lem_11210 {η : ℝ} (h : ℝ) (m i : ℕ) :
    (coreArithmeticDef_2620 η m i).convex_measure_eq_lem_2594 h η = (5 : ℝ≥0) • (coreArithmeticDef_780 η m i).convex_measure_eq_lem_2594 h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · simp only [coreArithmeticDef_780]
    field_simp
  · simp

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710.CoreArithmeticNs1030

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs3710

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Base

set_option maxHeartbeats 800000 in
open CoreArithmeticNs1030 in
theorem core_arithmetic_le_lem_6630 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) (ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + tendstoDef sc 9) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030.log_le_lem_1520 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ H W _ h_le_hyp_8788 h_le_hyp_13230 y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ val_fld_4958 polynomial_rings_le_lem_644
    _ _ h_step_hyp_46372 _
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hΘ : (100 : ℝ) ≤ Θ := H.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) H.prop_fld_1952
  have h_le_hyp_3220 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_eq_hyp_7168 (by positivity)
  have h_le_hyp_4048 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_log_hyp_372 := log_le_lem_554 h_le_hyp_4048
  have h_log_height_hyp_12 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow val_fld_2864]; ring
  have h_le_hyp_2042 : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_4558 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_le_hyp_10286 (by norm_num))
  have h_eq_hyp_5222 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_le_hyp_4558 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := H.polynomial_rings_exists_lem_300
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.prop_fld_2256
    have hκ : (κ : ℝ) ≤ Θ := H.prop_fld_1410
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_le_hyp_13692
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have val_fld_128 : η ≤ 1 / 50 := H.val_fld_128
  have h_step_hyp_44966 : η⁻¹ ≤ sc.T - 1 := by linarith [H.prop_fld_134]
  have hmn : m ≤ sc.n := H.combinatorics_graph_le_lem_680
  have hm1 : 1 ≤ m := H.m_pos
  have core_arithmetic_le_lem_1480 : ∀ α : MatrixLinearNs1586 κ m, (coreArithmeticDef_780 η m α.2).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η) := fun α => core_arithmetic_prop_lem_3046 hη hm1 _
  have hp : ∀ (α : MatrixLinearNs1586 κ m) j μ, (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ ≤ 1 := fun α j μ =>
    core_arithmetic_le_lem_2170 h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_le_hyp_6600 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_prod_ne_zero_hyp_6.le (one_le_pow₀ val_fld_5822)) h_le_hyp_8788
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) h_le_hyp_8788
  have h_log_le_hyp_632 : Real.log N ≤ Θ := H.exp_le_lem_612
  have h_mem_hyp_3974 : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := by
    obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    exact ((sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).1).trans (sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).2
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) H.prime_val_lt_lem_2.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_9384 : (h * sc.T) ^ c ≤ sc.Y := le_trans H.prime_val_lt_lem_2.convex_measure_le_lem_1784 h_le_hyp_11400
  have h_le_hyp_11368 : 1 ≤ sc.Y := le_trans (one_le_pow₀ h_le_hyp_4734) h_le_hyp_9384
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_eq_hyp_1020 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_eq_hyp_6070 : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos h_ne_zero_hyp_604, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_le_hyp_9384
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) h_eq_hyp_1020]
  have matrix_linear_prop_of_val_abs_lem : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : MatrixLinearNs1586 κ m),
      (∀ j μ, gg j μ = f ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.ConvexMeasureNs1206 sc Q gg) := by
    intro f hf core_arithmetic_eq_zero_lem_46 hf1 gg α hg Q _ hQ h_le_hyp_7830
    have IsSumExistsPred28 : gg = fun j μ => f ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst IsSumExistsPred28
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (coreArithmeticDef_780 η m α.2 j k))
      H.prime_val_lt_lem_2 hη val_fld_128 h_step_hyp_44966 hmn (core_arithmetic_eq_of_mono_lem_14 (core_arithmetic_le_lem_1480 α) f hf core_arithmetic_eq_zero_lem_46 hf1)).1 Q (h_eq_hyp_6070 Q hQ) h_le_hyp_7830
    rwa [core_arithmetic_eq_lem_13826 _ _ core_arithmetic_eq_zero_lem_46] at key
  have hex : ∀ (Q : MatrixLinearNs1586 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => min ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ) (1 / 5))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun j μ => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ - 1 / 5)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η +
          fun j μ => min ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ) (1 / 5)))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η +
          fun j μ => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ - 1 / 5))) := by
    intro Q _ _ h_le_hyp_7830 α
    have h_step_hyp_19758 := (h_le_hyp_7830 α).1
    have h_eq_hyp_5512 : Real.log (Q α) ≤ sc.T := by linarith [(h_le_hyp_7830 α).2]
    refine ⟨matrix_linear_prop_of_val_abs_lem (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => min z (1 / 5)) (fun _ _ h_eq_hyp_7932 => min_le_min_right _ h_eq_hyp_7932) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => z - 1 / 5) (fun _ _ h_eq_hyp_7932 => tsub_le_tsub_right h_eq_hyp_7932 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_eq_hyp_7932 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => core_arithmetic_le_lem_4016 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ h_eq_hyp_7932 => by dsimp only; gcongr) (by simp)
        (fun z hz => core_arithmetic_le_lem_4016 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512,
      matrix_linear_prop_of_val_abs_lem (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ h_eq_hyp_7932 => by dsimp only; gcongr) (by simp)
        (fun z hz => core_arithmetic_le_lem_4016 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_hyp_19758 h_eq_hyp_5512⟩
  have hcell : ∀ α : MatrixLinearNs1586 κ m, ∃ ζ : ZmodLogZmodStruct w sc W
      (fun j μ => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η j μ - 1 / 5), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.card_le_lem_534]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => coreArithmeticDef_780 η m α.2 j k - 1 / 5)
      H.prime_val_lt_lem_2 hη val_fld_128 h_step_hyp_44966 hmn (core_arithmetic_eq_of_mono_lem_14 (core_arithmetic_le_lem_1480 α) (fun z => z - 1 / 5) (fun _ _ h_eq_hyp_7932 => tsub_le_tsub_right h_eq_hyp_7932 _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [core_arithmetic_eq_lem_13826 _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) h_le_hyp_13230
    · have := Real.log_le_log h_prod_ne_zero_hyp_6 h_le_hyp_6600
      linarith
  have artin_galois_eq_lem_6348 := ConvexMeasureNs1482.convex_measure_prop_of_log_card_lem_84 (p := fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : MatrixLinearNs1586 κ m => W)
    h_step_hyp_56632 hσ hU' hθ h_ne_zero_hyp_2022 hp (fun _ => hq4) (fun _ => h_mem_hyp_3974) y hex hcell h_step_hyp_46372
  have h_step_hyp_45764 : ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η)
      (IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + tendstoDef sc 4) := by
    convert artin_galois_eq_lem_6348 using 2 with α
    funext j μ
    exact (inf_of_le_left (core_arithmetic_le_lem_3044 h m _ _ _)).symm
  have h_eq_hyp_8710 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_exists_hyp_24 : ∀ (Q : MatrixLinearNs1586 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η)) := by
    intro Q _ _ h_le_hyp_7830 α
    exact matrix_linear_prop_of_val_abs_lem (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (h_le_hyp_7830 α).1 (by linarith [(h_le_hyp_7830 α).2])
  have core_arithmetic_eq_of_matrix_lem_356 := ConvexMeasureNs1482.convex_measure_eq_of_log_card_lem_20 (q := fun _ : MatrixLinearNs1586 κ m => N) (y := IsZmodZmodPropPred38 (1 / 5) (fun _ : MatrixLinearNs1586 κ m => W) y)
    (p := fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + tendstoDef sc 4) h_step_hyp_56632 hσ h_eq_hyp_8710 5
  have h_le_hyp_918 := core_arithmetic_eq_of_matrix_lem_356 h_exists_hyp_24
  have h_deriv_dvd_hyp := h_le_hyp_918 h_step_hyp_45764
  have h_eq_hyp_9734 : (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) =
      fun α => (5 : ℝ≥0) • (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η := by
    funext α
    exact core_arithmetic_eq_lem_11210 h m α.2
  rw [h_eq_hyp_9734]
  refine CoreArithmeticNs2200.convex_measure_prop_lem_32 le_rfl ?_ h_deriv_dvd_hyp
  have hb := core_arithmetic_le_lem_2828 val_fld_5822 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg val_fld_2864.le _
  have h1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg val_fld_2864.le _
  have matrix_linear_eq_lem_8308 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [matrix_linear_eq_lem_8308]
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs3710
