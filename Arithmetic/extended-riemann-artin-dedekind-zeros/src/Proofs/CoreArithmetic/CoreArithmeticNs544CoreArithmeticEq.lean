module

public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure1018
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs544

theorem core_arithmetic_eq_lem_20836 {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have val_fld_2864 : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864, ← Real.rpow_neg val_fld_2864]; norm_num

theorem core_arithmetic_le_lem_3406 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) : (TensorLiouvilleNs168.logDef_38 η : ℝ) * η ≤ 1 := by
  unfold TensorLiouvilleNs168.logDef_38
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem log_exp_le_lem_34 {η : ℝ} (hη : 0 < η) : 0 ≤ TensorLiouvilleNs168.logDef_38 η := by
  unfold TensorLiouvilleNs168.logDef_38
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem disjoint_exists_lem {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one h_ne_zero_hyp_608
  have deriv_coeff_nat_deg_le_lem_6 : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) val_fld_2864]
    norm_cast
  have h_le_hyp_10940 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [h_le_hyp_10940, ← deriv_coeff_nat_deg_le_lem_6]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [h_le_hyp_10940]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), deriv_coeff_nat_deg_le_lem_6, Real.rpow_one]; ring

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs544

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

set_option maxHeartbeats 800000 in
theorem card_le_lem_1180 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ}
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → AbelianHeightsNs136} {D R o ε U : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : AbelianHeightsNs16 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : AbelianHeightsNs16 w sc h η (IsCoreArithmeticLePred38 h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (IsCoreArithmeticLePred38 h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, h_step_hyp_18126⟩ := log_card_le_lem_64
  obtain ⟨h_step_hyp_38348, coreArithmeticDef_1114, hW⟩ := log_le_lem_1588 hH
  obtain ⟨h_step_hyp_19470, hF⟩ := core_arithmetic_le_lem_4942 (max coreArithmeticDef_1114 (max cS 10))
  refine ⟨max h_step_hyp_19470 h_step_hyp_38348, max coreArithmeticDef_1114 (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨coreArithmeticDef_1054, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max coreArithmeticDef_1054 cS), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst h_step_hyp_2238 hmn val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0 h_eq_hyp_6942 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734
    h_norm_hyp_18 h_eq_hyp_7116 h_eq_hyp_2362 s
  have h_eq_hyp_8072 := hst.mono hx (le_max_left cF (max coreArithmeticDef_1054 cS)) le_rfl le_rfl
  have h_eq_hyp_4310 := hst.mono hx ((le_max_left coreArithmeticDef_1054 cS).trans (le_max_right cF (max coreArithmeticDef_1054 cS)))
    (le_max_left coreArithmeticDef_1114 (max cS 10)) le_rfl
  obtain ⟨h_step_hyp_56632, heC, h_eq_hyp_1070, h_step_hyp_57794, h_le_hyp_11400, -, h_step_hyp_56674, h_step_hyp_44408, h_le_hyp_14390, h_step_hyp_13526⟩ := hF' hx h_eq_hyp_8072
  clear hF hF'
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_hyp_56632.1
  have h_le_hyp_12366 : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) val_fld_5458
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12366
  clear val_fld_5458
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_eq_hyp_2366 : 10 ≤ max coreArithmeticDef_1114 (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max coreArithmeticDef_1114 (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have h_le_hyp_8502 : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ val_fld_5822 h_eq_hyp_2366).trans h_step_hyp_13526
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans h_le_hyp_8502
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_lt_hyp_1032 : 0 < η := hst.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 10000 := hst.step.convex_measure_le_lem_2342
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have matrix_linear_eq_lem_2406 : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have h_log_le_hyp_50 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have h_log_hyp_250 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul infPlaceFinPlaceDiscrDef.ne' val_fld_2864.ne'
  have h_step_hyp_36492 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  have h_eq_hyp_4784 : sc.T ≤ sc.Y := h_eq_hyp_1070.trans (h_step_hyp_57794.trans h_le_hyp_11400)
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := h_log_le_hyp_50.trans (Real.log_le_log val_fld_2864 h_eq_hyp_4784)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.coreArithmeticDef_1150.trans hst.prop_fld_430
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left h_log_hyp_74 core_arithmetic_le_lem_1142]
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.prop_fld_430
  have h_le_hyp_6878 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have h_le_hyp_7124 : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [h_log_hyp_250]; linarith) (by positivity)).trans h_eq_hyp_2362
  have h_log_le_hyp_1058 : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_log_hyp_372 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul infPlaceFinPlaceDiscrDef.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have h_log_le_hyp_56 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (one_le_pow₀ val_fld_5822))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := h_norm_hyp_18.trans hst.prop_fld_430
  have hn2 : 2 ≤ sc.n := hst.step.prop_fld_2204
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have matrix_linear_eq_lem_13028 : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this h_log_eq_hyp_6.le (by norm_num) (by positivity)]
  obtain ⟨h_step_hyp_4044, h_step_hyp_58010, h_step_hyp_37936⟩ := CoreArithmeticNs544.core_arithmetic_eq_lem_20836 val_fld_5822
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have h_le_hyp_3220 : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) h_eq_hyp_2366).trans h_le_hyp_14390
  have h_le_hyp_3956 : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_hyp_3220
  have h_le_hyp_13736 : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_le_hyp_3220
  have h_le_hyp_9176 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans h_le_hyp_3220)
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := le_trans (by norm_num) h_le_hyp_9176
  have h_le_hyp_4094 : t ^ 2 ≤ sc.T := by rw [← h_step_hyp_4044]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_4366 : (100 : ℝ) ≤ t := le_trans (by norm_num) h_le_hyp_9176
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_4366 matrix_linear_exists_lem_1318]
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_eq_hyp_6070 : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_le_hyp_9176 : (10 : ℝ) ^ 6 ≤ t) matrix_linear_exists_lem_1318]
  have val_iff_lem_104 : t ≤ t ^ 100 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_3690 : 100 * t ^ 100 ≤ sc.T := by
    rw [← h_step_hyp_4044]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right h_le_hyp_4366 (pow_nonneg matrix_linear_exists_lem_1318 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
  rw [h_step_hyp_58010] at val_fld_4958 polynomial_rings_le_lem_644
  obtain ⟨hj1, hj2, h_step_hyp_19028⟩ := CoreArithmeticNs544.disjoint_exists_lem val_fld_5822
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with h_step_hyp_56164
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h_log_eq_hyp_6.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have h_le_hyp_950 : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_50 h_le_hyp_6878, mul_nonneg h_le_hyp_6878 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_le_hyp_4196 : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have h_le_hyp_14310 : 2 * j * h₀ ≤ e := by omega
  have deriv_card_coeff_prop_lem : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have h_lt_hyp_532 : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right h_lt_hyp_532 (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have h_le_hyp_10602 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_10376 : (5 : ℝ) ≤ Θ ^ (max coreArithmeticDef_1114 (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have h_le_hyp_244 : 5 * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right h_le_hyp_10376 h_le_hyp_10602) h_step_hyp_44408
  have h_le_hyp_12904 : o₁ sc ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hcle : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_1000 : 0 ≤ o₁ sc := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  have hc0 : 0 ≤ ConvexMeasureNs1482.convexMeasureDef_656 sc := by unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef; positivity
  have h_log_card_le_hyp : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) h_le_hyp_6660.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt h_log_card_le_hyp
      _ = Θ := Real.sqrt_sq h_le_hyp_6660.le
  have h_le_hyp_7788 := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have h_sqrt_hyp_62 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq h_log_le_hyp_1058 (by linarith) h_le_hyp_6660.le]
  have h_step_hyp_53286 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
  have h_le_hyp_8026 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 val_fld_2864.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have core_arithmetic_prop_lem_2620 : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) h_le_hyp_6660.le]
    have h_eq_zero_hyp_18 : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul matrix_linear_eq_lem_2406 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by linarith)]
  have h_le_hyp_3800 : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg matrix_linear_exists_lem_1318 100]
  obtain ⟨hSup, h_log_height_finrank_le_hyp⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx h_eq_hyp_4310 hmn h_le_hyp_3800
  have h_log_le_hyp_710 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max coreArithmeticDef_1054 cS) : ℕ) := by
      exact_mod_cast (le_max_right coreArithmeticDef_1054 cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_log_hyp_250]; linarith
    have h3 := hst.log_le_fld_56
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have h_le_hyp_756 : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg h_le_hyp_6660.le 3), pow_nonneg h_le_hyp_6660.le 3]
  have h_le_hyp_2042 : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg h_le_hyp_6660.le 3]
  have h_le_hyp_5494 : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_le_hyp_13736
  have prop_fld_1586 : Θ ≤ sc.T := by linarith
  have h_abs_le_hyp_42 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_12366 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg val_fld_2864.le 8)]
  have h_le_hyp_8624 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left h_le_hyp_8502 (by positivity)
  have h_step_hyp_14216 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have h_step_hyp_5856 : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have h_log_hyp_426 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have h_step_hyp_7288 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left h_log_hyp_426 (pow_nonneg val_fld_2864.le 6)]
  have h_tendsto_hyp_58 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_12366 val_fld_2864.le]
  have h_le_hyp_7628 : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg val_fld_2864.le 8]
  have coreArithmeticDef_2274 : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← h_step_hyp_4044]
    field_simp
  have h_le_hyp_13338 : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) matrix_linear_exists_lem_1318]
  have h_le_hyp_11350 : 6 * Θ ≤ U := by linarith
  have polynomial_rings_eq_lem_5442 := h_step_hyp_18126 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := TensorLiouvilleNs168.logDef_38 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (h_step_hyp_30626 := sc.T⁻¹) e j h₀
    h_step_hyp_56632 (heC.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hCS))) hSup h_step_hyp_2238 infPlaceFinPlaceDiscrDef h_lt_hyp_1032
    (CoreArithmeticNs544.log_exp_le_lem_34 h_lt_hyp_1032) deriv_card_coeff_prop_lem le_rfl matrix_linear_eq_lem_13028
    (by rw [h_step_hyp_58010]; linarith [mul_le_mul hM hz (by linarith) h_le_hyp_6660.le])
    h_step_hyp_56674
    (by linarith [mul_le_mul hM hz (by linarith) h_le_hyp_6660.le])
    (by
      have core_arithmetic_prop_lem_2620 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ h_le_hyp_6660.le]
      have h_eq_zero_hyp_18 : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul matrix_linear_eq_lem_2406 (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right val_fld_5822 (pow_nonneg val_fld_2864.le 7), pow_nonneg val_fld_2864.le 7])
    (by linarith [mul_le_mul matrix_linear_eq_lem_2406 h_step_hyp_12692 h_step_hyp_14068 (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have h_ne_zero_hyp_1368 : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left h_le_hyp_5494 infPlaceFinPlaceDiscrDef.le
      have val_fld_2436 := mul_le_mul_of_nonneg_left h_tendsto_hyp_58 infPlaceFinPlaceDiscrDef.le
      have val_fld_5392 : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right prop_fld_1586 (pow_nonneg val_fld_2864.le 7)]
      linarith [mul_le_mul matrix_linear_eq_lem_2406 hA h_ne_zero_hyp_1368 (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [h_step_hyp_58010]; linarith [pow_nonneg matrix_linear_exists_lem_1318 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    h_log_height_finrank_le_hyp Fintype.card_pos
    (by rw [h_step_hyp_58010]; linarith)
    (by linarith)
    hj1 hj2 h_le_hyp_14310
  obtain ⟨s0, hs0⟩ := polynomial_rings_eq_lem_5442 s
  have val_fld_5644 : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
  have h_log_hyp_460 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right val_fld_5644 (pow_nonneg val_fld_2864.le 7)]
  obtain ⟨s1, hy⟩ := AbelianHeightsNs16.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left h_log_hyp_460 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg h_le_hyp_6660.le 3)])
    (by
      rw [h_step_hyp_37936, coreArithmeticDef_2274]
      have h_mem_hyp_3554 : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right h_mem_hyp_3554 h_le_hyp_1724
      have h2 := mul_le_mul_of_nonneg_right h_mem_hyp_3554 h_le_hyp_8026
      have h3 := mul_le_mul_of_nonneg_right h_le_hyp_13338 h_le_hyp_8026
      linarith)
    (by
      have val_fld_3716 := CoreArithmeticNs544.core_arithmetic_le_lem_3406 h_lt_hyp_1032 (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have h_lt_hyp_1136 : (m : ℝ) * (((TensorLiouvilleNs168.logDef_38 η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left val_fld_3716 hm0]
      have h_le_hyp_15132 : Real.sqrt (m * (((TensorLiouvilleNs168.logDef_38 η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h_lt_hyp_1136 (by positivity))
      have h_sum_hyp_8 : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right polynomial_rings_lt_lem_106 h_le_hyp_1000,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact convex_measure_prop_lem_32
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 h_le_hyp_10602,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + ConvexMeasureNs1482.tendstoDef sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
