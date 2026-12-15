module
public import Proofs.ConvexMeasure.CoreArithmeticNs872AbsExistsPred16
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.CutOutInWeightLogZmodLe
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1158LogLe398
public import Proofs.CoreArithmetic.CoreArithmeticNs2406LogLe1106

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open Classical

namespace ArtinGaloisNs720

theorem convex_measure_prop_lem_1180 {P : AbelianHeightsNs136} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) : P.ConvexMeasureSitesNs2 m k₀ (logDef_50 η) := by
  unfold AbelianHeightsNs136.ConvexMeasureSitesNs2 at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k coeff_ne_zero_of_val_lem
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold TensorLiouvilleNs168.logDef_38 logDef_50
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end ArtinGaloisNs720

set_option maxHeartbeats 800000 in
theorem exp_card_le_lem_14 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {h_step_hyp_58240 : Φ × Fin (sc.n + 1) → AbelianHeightsNs136} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν h_step_hyp_550 U δ δ₁ : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    CombinatoricsGraphNs h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 →
    CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_step_hyp_58240 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_step_hyp_550 → h_step_hyp_550 ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → eq₁ ≤ eq → e'' + 3 * convexMeasureDef_68 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : AbelianHeightsNs16 w sc h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨h_step_hyp_53090, h_step_hyp_4818, C₁, hC₁, hrc⟩ := exp_card_le_lem_10 hH
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ArtinDedekindLSeries.CutOutInWeight.log_zmod_le_lem_4
  obtain ⟨h_step_hyp_60790, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := core_arithmetic_le_lem_4942 (h_step_hyp_4818 + coreArithmeticDef_2748 + 8)
  obtain ⟨h_step_hyp_46334, hsup⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.abelian_heights_eq_lem_2442 hH
  refine ⟨max h_step_hyp_53090 (max h_step_hyp_60790 h_step_hyp_46334), h_step_hyp_4818 + coreArithmeticDef_2748 + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, h_le_hyp_2100⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1140 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, h_ideal_hyp_58⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc polynomial_rings_eq_of_mvpoly_poly_lem_1140 hsup
  refine ⟨2 * (c₁ + c₂ + cS + coreArithmeticDef_2748 + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η Φ _ _ _ h_step_hyp_58240 k₀ eq eq₁ e'' D R o ν h_step_hyp_550 U δ δ₁ hx hS hN hX h_eq_hyp_4572 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0
    h_eq_hyp_6942 h_le_hyp_1724 h_le_hyp_14604 prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 h_lt_hyp_468 h_step_hyp_35664 h_log_le_hyp_640 heq h_le_hyp_3394 he'' h_step_hyp_32896
  set c₀ : ℕ := c₁ + c₂ + cS + coreArithmeticDef_2748 + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨h_step_hyp_56632, he, h_eq_hyp_1070, h_step_hyp_57794, h_le_hyp_11400, -, h_eq_hyp_1778, h_step_hyp_59614, prop_fld_1586, h_step_hyp_36452⟩ :=
    hsf' hx (MatrixLinearNs1402.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_hyp_56632.1
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_height_hyp_12 : (5000 : ℝ) ≤ Real.log sc.T := CoreArithmeticNs1158.log_le_lem_398 h_step_hyp_56632.1
  have h_log_le_hyp_614 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) h_log_height_hyp_12
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_mem_hyp_3464 : (100 : ℝ) ≤ h_step_hyp_47426 := hS.prop_fld_1494
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hS.prop_fld_430
  have hn2 : 2 ≤ sc.n := hS.step.prop_fld_2204
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_lt_hyp_1728 (h_eq_hyp_1070.trans (h_step_hyp_57794.trans h_le_hyp_11400))
  have h_le_hyp_11368 : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (h_log_height_hyp_12.trans hY)
  have h_le_hyp_1174 : (sc.n : ℝ) * 5000 ≤ h_step_hyp_47426 :=
    (mul_le_mul_of_nonneg_left (h_log_height_hyp_12.trans hY) core_arithmetic_le_lem_1142).trans hS.coreArithmeticDef_1150
  have h_le_hyp_14010 : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right core_arithmetic_le_lem_1142 (by norm_num)) (h_le_hyp_1174.trans h_le_hyp_1522)
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_36452
  have h_le_hyp_2020 : (0 : ℝ) < h := lt_of_lt_of_le one_pos h_step_hyp_26740
  have h_mem_hyp_2814 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_lt_hyp_1728 h_eq_hyp_1070
  have h_log_le_hyp_1058 : Real.log sc.T ≤ Θ := h_mem_hyp_2814.trans (hS.hT.trans h_le_hyp_1522)
  have h_card_hyp_30 : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) h_log_le_hyp_614).trans
      ((mul_le_mul_of_nonneg_left h_mem_hyp_2814 (Nat.cast_nonneg _)).trans hS.log_le_fld_56)
  have h_step_hyp_19836 : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    CoreArithmeticNs1158.abelian_heights_le_lem_58 h_lt_hyp_1728 h_log_le_hyp_614 (h_card_hyp_30 (2 * a) ha) hN'
  have h_le_hyp_3998 : (convexMeasureDef_68 (1 / 20) sc.n : ℝ) + 1 ≤ h_step_hyp_47426 := CoreArithmeticNs1158.core_arithmetic_le_lem_3180 h_le_hyp_1174 h_mem_hyp_3464
  have h_eq_hyp_702 : (convexMeasureDef_68 (1 / 20) sc.n : ℝ) ≤ h_step_hyp_47426 := le_trans (le_add_of_nonneg_right zero_le_one) h_le_hyp_3998
  have h_eq_hyp_6304 := CoreArithmeticNs1158.card_le_lem_1054 hS.step.names (h_le_hyp_3998.trans h_le_hyp_1522)
  have h_le_hyp_11598 : 1 / (1 / 20 : ℝ) ≤ h_step_hyp_47426 := le_trans (by norm_num) h_mem_hyp_3464
  have h_le_hyp_14926 : Θ ≤ Θ ^ 2 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_2356 : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660
  have h_step_hyp_19560 : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ h_le_hyp_10286 ha).trans hS.step.pow_le
  have h_le_hyp_3790 : Θ ^ 2 ≤ sc.T := h_step_hyp_19560 2 (by omega)
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_le_hyp_6736 : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans (prop_fld_1586.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_718 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have h_le_hyp_954 : 100 * Θ ≤ Θ ^ 8 := h_le_hyp_2356.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) h_le_hyp_718)
  have h_le_hyp_14390 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_hyp_954.trans h_le_hyp_6736
  have h_le_hyp_15286 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right h_le_hyp_6736 (by norm_num)) val_fld_4958
  have hS2 : MatrixLinearNs1402 ce c₁ h_step_hyp_4818 B x h_step_hyp_47426 (Θ ^ 2) sc h η (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n)) := by
    have h2 : MatrixLinearNs1402 ce (c₀ * 2) (h_step_hyp_4818 + coreArithmeticDef_2748 + 8) B x h_step_hyp_47426 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact MatrixLinearNs1402.mono hx (by omega) (by omega) le_rfl (MatrixLinearNs1402.pow hx (by norm_num) h_eq_hyp_6304 h2)
  obtain ⟨u, -⟩ := h_le_hyp_2100 (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN h_eq_hyp_702 h_le_hyp_11598 hX h_eq_hyp_4572
    (le_trans (div_le_div_of_nonneg_left matrix_linear_exists_lem_1318 (by norm_num) (by norm_num)) val_fld_4958) polynomial_rings_le_lem_644 h_step_hyp_14068 (h_step_hyp_12692.trans h_le_hyp_14926) hD0
    (h_eq_hyp_6942.trans (mul_le_mul_of_nonneg_left h_le_hyp_14926 h_le_hyp_2020.le)) h_le_hyp_1724
    (h_le_hyp_14604.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))) le_rfl heq prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 h_lt_hyp_468 h_step_hyp_35664
    (h_log_le_hyp_640.trans h_le_hyp_14926) (by omega) (by omega) (by omega)
    (h_step_hyp_32896.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear h_le_hyp_2100
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.prop_fld_1722
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.val_fld_6058.le⟩))
  obtain ⟨q₀, h_step_hyp_15492, h_step_hyp_1458, h_step_hyp_22926⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨h_card_le_hyp_320, h_step_hyp_8324⟩ := CoreArithmeticNs1158.core_arithmetic_le_lem_4094 hX1 h_step_hyp_1458 h_step_hyp_22926
  clear h_step_hyp_1458 h_step_hyp_22926
  have h_le_hyp_470 : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans h_le_hyp_1522
  have h_le_hyp_13984 : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) h_le_hyp_6660) h_le_hyp_2356) h_le_hyp_3790
  have h_le_hyp_7478 : (q₀ : ℝ) ≤ sc.T := h_step_hyp_8324.trans ((mul_le_mul_of_nonneg_left h_le_hyp_470 (by norm_num)).trans h_le_hyp_13984)
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans (by linarith) h_le_hyp_13984
  have h_eq_hyp_260 := h_ideal_hyp_58 (2 * c₀) (by omega) B x w sc h η sc.n k₀ (logDef_50 η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.prime_val_lt_lem_2 h_step_hyp_56632 hN.val_fld_6058 (le_trans hS.step.convex_measure_le_lem_2342 (by norm_num))
    (hN.prop_fld_1722.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.val_fld_6058.le))) h_step_hyp_15492 h_le_hyp_7478
    (CoreArithmeticNs1158.exp_le_lem_218 hN.val_fld_6058 hS.step.convex_measure_le_lem_2342 h_card_le_hyp_320 h_ne_zero_hyp_2010)
    (h_le_hyp_470.trans (h_le_hyp_14926.trans h_le_hyp_3790))
    (CoreArithmeticNs1158.exp_le_lem_216 h_le_hyp_2020 hS.prime_val_lt_lem_2.prop_fld_2040 (h_le_hyp_470.trans (h_le_hyp_14926.trans h_le_hyp_3790)))
    ((CoreArithmeticNs1158.exp_le_lem_34 hN.val_fld_6058 hS.step.convex_measure_le_lem_2342).trans (le_trans (by norm_num) h_ne_zero_hyp_2010))
    (CoreArithmeticNs1158.core_arithmetic_le_of_exp_lem_22 hN.val_fld_6058 hS.step.eta hN.prop_fld_1722 h_le_hyp_470 (le_trans (by norm_num) hΘ) (h_step_hyp_19560 3 (by omega)))
    le_rfl
    (CoreArithmeticNs1158.core_arithmetic_le_lem_360 (h_card_hyp_30 cS (by omega)) (by exact_mod_cast hn2) h_le_hyp_11368)
    (CoreArithmeticNs1158.log_le_lem_302 polynomial_rings_le_lem_644 htT (le_trans (by linarith) h_le_hyp_14390) (h_log_le_hyp_1058.trans (le_trans (by linarith) h_le_hyp_14390)) h_le_hyp_6660)
  have h_log_hyp_70 : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [CoreArithmeticNs1158.log_exists_lem_20]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_le_hyp_1522)
  have h_step_hyp_3212 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.coreArithmeticDef_1150.trans h_le_hyp_1522) (by norm_num)
  obtain ⟨CoreArithmeticNs842, h_ne_zero_hyp_604, hQq, h_step_hyp_20778, h_le_hyp_1918⟩ := CoreArithmeticNs1158.log_le_lem_328
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ val_fld_5822))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := CoreArithmeticNs1158.core_arithmetic_le_lem_1316 (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) h_le_hyp_15286 h_le_hyp_718 h_le_hyp_2356
      linarith)
    (by
      have := CoreArithmeticNs1158.core_arithmetic_le_lem_1316 (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) h_le_hyp_15286 h_le_hyp_718 h_le_hyp_2356
      linarith)
  have : NeZero CoreArithmeticNs842 := ⟨h_ne_zero_hyp_604.ne'⟩
  obtain ⟨hs1, h_le_hyp_1842, h_log_hyp_190⟩ := CoreArithmeticNs1158.witt_subspace_le_lem_780 (W := Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) h_eq_hyp_6304
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans h_le_hyp_1522)) hΘ
  have h_le_hyp_10488 : ((IsNormLtPred4 (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (core_arithmetic_le_lem_1960 hN).1)]; exact (core_arithmetic_le_lem_1960 hN).2
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ ((IsNormLtPred4 (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := CoreArithmeticNs1158.core_arithmetic_eventually_lem_2 h_ne_zero_hyp_2022 h_le_hyp_10488 hs1 h_le_hyp_1842 val_fld_5822 h_log_le_hyp_1058 hΘ
  have h_le_hyp_8494 : Θ ^ 13 ≤ sc.T := h_step_hyp_19560 13 (by omega)
  have h_sum_le_hyp_132 : (0 : ℝ) ≤ ∑ l, (convexMeasureDef_380 (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h_prod_eq_hyp_8 : ∑ l, (convexMeasureDef_380 (1 / 20) sc.n l : ℝ) ≤ (convexMeasureDef_68 (1 / 20) sc.n : ℝ) + 1 := sum_le_lem_1260 hN
  have hρ : (convexMeasureDef_276 (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold convexMeasureDef_276; push_cast
    have : (2 : ℝ) * sc.n ≤ h_step_hyp_47426 := le_trans (mul_le_mul_of_nonneg_right (by norm_num) core_arithmetic_le_lem_1142 |>.trans_eq (mul_comm _ _))
      h_le_hyp_1174
    linarith
  have h_step_hyp_4904 : 0 ≤ h_step_hyp_550 := CoreArithmeticNs1158.core_arithmetic_le_lem_5952 (by exact_mod_cast Fintype.card_pos) h_step_hyp_35664
  have h_le_hyp_8152 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_step_hyp_36452
  have h_log_eq_hyp_6 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) h_lt_hyp_1728.ne']
    have := hS.hT
    linarith
  have h_card_lt_hyp := CoreArithmeticNs2406.log_le_lem_1106 (K := ⌈C₁⌉₊) h_sum_le_hyp_132 (h_prod_eq_hyp_8.trans (h_le_hyp_3998.trans h_le_hyp_1522)) hD0 h_eq_hyp_6942
    (le_trans (by norm_num) hC₁) (CoreArithmeticNs1158.core_arithmetic_le_lem_1734 (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) h_eq_hyp_6304
    (Nat.cast_nonneg _) hρ h_step_hyp_4904 h_log_le_hyp_640 hΘ (h_step_hyp_19560 _ (by omega)) h_le_hyp_8152 h_log_eq_hyp_6
  have val_fld_1694 : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, h_step_hyp_46372⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := logDef_50 η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => CoreArithmeticNs842) (K := convexMeasureDef_426 (β := 1 / 20) h η h_step_hyp_58240) (P' := convexMeasureDef_86 (β := 1 / 20) h η k₀)
    (P := convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (CoreArithmeticNs1070 := Real.sqrt sc.n)
    (s := (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (IsNormLtPred4 (1 / 20) sc.n).toNNReal u.u h_step_hyp_56632 (CoreArithmeticNs1158.tot_deg_le_lem_36 he (by omega) val_fld_5822) h_eq_hyp_260
    (fun α => ArtinGaloisNs720.convex_measure_prop_lem_1180 hN.val_fld_6058 hN.prop_fld_1722
      (ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.core_arithmetic_prop_lem_3568 hN (fun β => core_arithmetic_prop_lem_2476 hN h_eq_hyp_4572 β) α))
    (fun α => core_arithmetic_prop_lem_3640 hN.h_pos hN.val_fld_6058 hN.val_fld_5168 hN.prop_fld_1198 hN.prop_fld_2116 hN.prop_fld_1722 α)
    (fun α => ArtinGaloisNs720.convex_measure_prop_lem_1180 hN.val_fld_6058 hN.prop_fld_1722 (core_arithmetic_prop_lem_1776 hN α)) h_le_hyp_10488
    (fun α j k => core_arithmetic_prop_lem_3346 hN h_eq_hyp_4572 α j k) (fun α j k => core_arithmetic_prop_lem_914 hN α j k)
    (h_eq_hyp_6304.trans ((pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans h_le_hyp_6736))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (CoreArithmeticNs1158.sqrt_le_lem_32 (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (h_le_hyp_14010.trans (le_trans (le_mul_of_one_le_left h_le_hyp_6660 (by norm_num)) h_le_hyp_14390)))
    (fun α => (ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs642.convex_measure_le_lem_3722 hN.h_pos hN.val_fld_6058 (le_trans hS.step.convex_measure_le_lem_2342 (by norm_num))
      le_rfl (core_arithmetic_prop_lem_1776 hN α)).trans (Real.sq_sqrt core_arithmetic_le_lem_1142).ge)
    (CoreArithmeticNs1158.log_le_lem_686 polynomial_rings_le_lem_644 h_log_le_hyp_1058 (le_trans (by linarith) h_le_hyp_14390) h_le_hyp_6660)
    (fun _ => CoreArithmeticNs1158.core_arithmetic_le_lem_1316 (by linarith) h_le_hyp_15286 h_le_hyp_718 h_le_hyp_2356)
    (CoreArithmeticNs1158.core_arithmetic_le_lem_2532 (Real.log_le_log (by exact_mod_cast h_step_hyp_15492.pos) (h_le_hyp_7478.trans (h_eq_hyp_1070.trans (h_step_hyp_57794.trans h_le_hyp_11400))))
      (h_card_hyp_30 cS (by omega)) h_le_hyp_11368)
    (by
      have hb : ((coreArithmeticDef_2748 : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := h_card_hyp_30 (coreArithmeticDef_2748 + 60) (by omega)
        push_cast at this
        linarith
      exact CoreArithmeticNs1158.exp_abs_eq_zero_lem h_step_hyp_3212 hb h_le_hyp_15286 h_le_hyp_718 h_le_hyp_2356)
    (fun _ => CoreArithmeticNs1158.sum_le_lem_402 (h_step_hyp_19836 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => CoreArithmeticNs1158.sum_le_lem_402 (h_step_hyp_19836 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => CoreArithmeticNs1158.sum_le_lem_402 (h_step_hyp_19836 coreArithmeticDef_2748 sc.n (by omega) le_rfl) (by omega))
    (fun _ => CoreArithmeticNs1158.log_le_lem_618 h_step_hyp_15492.pos h_step_hyp_8324 (h_card_hyp_30 cS (by omega)) h_step_hyp_32896 (by omega))
    (fun _ => CoreArithmeticNs1158.log_le_lem_618 h_step_hyp_15492.pos h_step_hyp_8324 (h_card_hyp_30 cS (by omega)) h_step_hyp_32896 le_rfl)
    (fun _ => hQq) (fun _ => ⟨h_step_hyp_20778, h_le_hyp_1918⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : ArtinGaloisNs1314 Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          CoreArithmeticNs1158.log_exists_lem_20]
        exact h_log_hyp_190
      have h_step_hyp_47622 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact h_step_hyp_19560 12 (by omega)
      have h_eq_hyp_1182 := CoreArithmeticNs1158.log_le_lem_506 h_ne_zero_hyp_2022 h_le_hyp_10488 hs1 h_le_hyp_1842 val_fld_5822 h_log_le_hyp_1058 hΘ
      have log_height_finrank_le_lem_62 := log_prop_of_card_lem_4 h_eq_hyp_1778 (IsNormLtPred4 (1 / 20) sc.n).toNNReal (h_le_hyp_10488.trans val_fld_5822) hs1 (h_le_hyp_1842.trans (h_step_hyp_19560 4 (by omega)))
        hcard h_step_hyp_47622 (h_eq_hyp_1182.trans h_le_hyp_8494) ((le_add_of_nonneg_right val_fld_1694).trans h_card_lt_hyp) u.rat
      refine (core_arithmetic_le_lem_6662 log_height_finrank_le_lem_62 X hX').trans ?_
      have h_le_hyp_1830 : o ≤ 1 := h_le_hyp_14604.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
      have h_step_hyp_37936 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
      exact CoreArithmeticNs1158.log_le_lem_568 le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left h_le_hyp_1830 (by positivity)).trans_eq (mul_one _)) h_step_hyp_37936)
        h_ne_zero_hyp_2022 h_le_hyp_10488 hs1 h_le_hyp_1842 val_fld_5822 h_log_le_hyp_1058 hΘ (h_step_hyp_19560 28 (by omega)))
    u.upper u.mod h_eq_hyp_1778 hs1 (h_le_hyp_1842.trans (h_step_hyp_19560 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, CoreArithmeticNs1158.log_exists_lem_20]
      linarith)
    (by linarith)
    (by linarith)
  have h_step_hyp_57098 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.convex_measure_le_lem_2342 (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (h_step_hyp_4818 + coreArithmeticDef_2748 + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ h_le_hyp_10286 (by omega))
  obtain ⟨h_step_hyp_52326, h_le_hyp_1006, h_step_hyp_42224, h_step_hyp_60680⟩ := CoreArithmeticNs2406.tensor_liouville_le_lem_172 val_fld_5822 hN.val_fld_6058 (le_trans hS.step.convex_measure_le_lem_2342 (by norm_num)) hP h_step_hyp_59614
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_1836 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) h_le_hyp_14390
  have h_mem_hyp_1858 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)) htT
  have hκ := CoreArithmeticNs2406.core_arithmetic_le_lem_1436 (M := (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    val_fld_5822 (by positivity) (h_eq_hyp_6304.trans h_le_hyp_3790) matrix_linear_exists_lem_1318 h_mem_hyp_1858 (by positivity) h_step_hyp_60680
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ ∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold sumIntegralDef
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : ArtinGaloisNs1314 Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs642.convex_measure_le_lem_3722 hN.h_pos hN.val_fld_6058 (le_trans hS.step.convex_measure_le_lem_2342 (by norm_num))
            le_rfl (core_arithmetic_prop_lem_1776 hN α)).trans (Real.sq_sqrt core_arithmetic_le_lem_1142).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_hyp_12162 : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have h_sqrt_le_hyp_8 : Real.sqrt sc.n ≤ sc.n := CoreArithmeticNs1158.sqrt_le_lem_32 (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have h_lt_hyp_2108 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hce : (0 : ℝ) ≤ ConvexMeasureNs1482.convexMeasureDef_656 sc := by unfold ConvexMeasureNs1482.convexMeasureDef_656 ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_5262 : (0 : ℝ) ≤ artinGaloisDef_72 ((Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold artinGaloisDef_72; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (IsSqrtExistsPred2 sc (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (convexMeasureDef_770 h η (convexMeasureDef_854 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * ConvexMeasureNs1482.tendstoDef sc 4) (8 * δ₁ + Real.sqrt η + 4 * ConvexMeasureNs1482.tendstoDef sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℝ)]
    unfold IsSqrtExistsPred2
    refine (CoreArithmeticNs2406.sqrt_le_lem_34 hM1 h_ne_zero_hyp_1506 hG h_le_hyp_12162 (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (CoreArithmeticNs2406.abelian_heights_le_lem_966 (Real.sqrt_nonneg _) h_sqrt_le_hyp_8 prop_fld_1244 h_le_hyp_2888 hN.val_fld_6058.le
      h_step_hyp_52326 h_le_hyp_1006 h_step_hyp_42224 hκ) (by linarith)
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ convexMeasureDef_276 (1 / 20) sc.n by unfold convexMeasureDef_276; omega)
  obtain ⟨st', hst'⟩ := AbelianHeightsNs16.mono
    (CoreArithmeticNs2406.log_le_lem_538 h_prod_eq_hyp_8 hD0 (le_trans (by norm_num) hC₁) hM1 h_le_hyp_10326 h_step_hyp_4904 hΘ h_le_hyp_3790 h_le_hyp_8152 h_log_eq_hyp_6)
    (hrange.trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num : 13 ≤ 40)))
    (CoreArithmeticNs2406.core_arithmetic_le_lem_6528 h_le_hyp_10488 val_fld_5822 h_le_hyp_1836) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact convex_measure_prop_lem_32 (CoreArithmeticNs2406.core_arithmetic_le_lem_3318 h_log_le_hyp_1058 hΘ) (by linarith) h_step_hyp_46372

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

end
