module
public import Proofs.ConvexMeasure.CoreArithmeticNs3244ConvexMeasure1180
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLePart4
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure1018
public import Proofs.ConvexMeasure.ConvexMeasureNs80ConvexMeasureEq
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.CoreArithmetic.CoreArithmeticNs544CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.ConvexMeasure.ConvexMeasureNs1184LogIntegralLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1832LogExpLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1832CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1832SqrtLe52
public import Proofs.CoreArithmetic.CoreArithmeticNs1832CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1832CardEq532

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open Classical

set_option maxHeartbeats 800000 in
theorem exp_card_le_lem_16 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {h_step_hyp_58240 : Φ × Fin (sc.n + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν U δ δ₁ MatrixLinearNs2122 h_step_hyp_550 : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    CombinatoricsGraphNs h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 →
    CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_step_hyp_58240 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ MatrixLinearNs2122 → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * MatrixLinearNs2122 →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ h_step_hyp_550 → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_step_hyp_550 → h_step_hyp_550 ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * convexMeasureDef_68 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ h_step_hyp_47426 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    IsConvexMeasurePropPred38 w sc h η sc.n (Λ := Fin N × CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀) (fun α => coreArithmeticDef_1922 η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (MatrixLinearNs2122 + sc.n * h_step_hyp_550 + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨h_step_hyp_53090, C₁, C, val_fld_5610, h_step_hyp_52572⟩ := exp_card_le_lem_14 hH
  obtain ⟨h_step_hyp_60790, C₂, h_step_hyp_18126⟩ := card_le_lem_1180 hH
  obtain ⟨coreArithmeticDef_926, h_step_hyp_18150⟩ := log_le_lem_1256
  obtain ⟨cf, h_step_hyp_23190⟩ := log_le_lem_36
  obtain ⟨h_step_hyp_46334, C₃, hSup⟩ := log_exp_le_lem_120 hH
  obtain ⟨h_step_hyp_42884, C₄, h_step_hyp_7504⟩ := log_le_lem_1588 hH
  obtain ⟨h_step_hyp_4566, h_cont_hyp_256⟩ := core_arithmetic_le_lem_4942 (coreArithmeticDef_926 + cf + 10 ^ 6)
  refine ⟨h_step_hyp_53090 + h_step_hyp_60790 + h_step_hyp_46334 + h_step_hyp_42884 + h_step_hyp_4566, C₁ + C₂ + C₃ + C₄ + (coreArithmeticDef_926 + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [val_fld_5610], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := h_step_hyp_52572 ce (by omega)
  obtain ⟨c₂, hS⟩ := h_step_hyp_18126 ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := h_step_hyp_7504 ce (by omega)
  obtain ⟨h_step_hyp_20200, hF⟩ := h_cont_hyp_256 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + h_step_hyp_20200 + coreArithmeticDef_926 + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ h_step_hyp_58240 k₀ D R o ν U δ δ₁ MatrixLinearNs2122 h_step_hyp_550 hx hSt hN hk₀ hX h_step_hyp_5954
    val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236 h_le_hyp_4362 h_norm_le_hyp_112 h_le_hyp_1724 h_le_hyp_14604 h_lt_hyp_468 h_le_hyp_9826 h_step_hyp_35664 h_step_hyp_39230 prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 h_step_hyp_12210 h_le_hyp_3394 hneq he''
    deriv_card_coeff_prop_lem hG hnn hN1 hN2 h_step_hyp_26740 h_log_height_hyp h_le_hyp_6706 h_ideal_norm_ideal_ne_zero_hyp_6 h_step_hyp_15468
  obtain ⟨h_step_hyp_56632, he, h_le_hyp_5430, h_le_hyp_9464, h_le_hyp_11400, -, h_step_hyp_6722, -, prop_fld_1586, h_eq_hyp_1070⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_hyp_56632.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_5458
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have h_norm_hyp_30 := CoreArithmeticNs1832.log_exp_le_lem_100 val_fld_5458
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have h_le_hyp_9028 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := hSt.prop_fld_430
  have h_le_hyp_13736 : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ h_le_hyp_9028 (by omega)).trans prop_fld_1586
  have hps := CoreArithmeticNs1832.core_arithmetic_le_lem_4768 hΘ h_le_hyp_13736
  have matrix_linear_exists_lem_288 := CoreArithmeticNs1832.core_arithmetic_le_lem_518 val_fld_5458 hΘ h_le_hyp_13736
  have h_le_hyp_1720 : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_9028 hk) (by positivity)) matrix_linear_exists_lem_288
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := CoreArithmeticNs1832.core_arithmetic_le_lem_3544 val_fld_5458 (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ h_le_hyp_9028 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have h_mem_hyp_2814 : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_eq_hyp_1070
  have h_step_hyp_27396 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_mem_hyp_2814
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith only [h_step_hyp_27396]
  have h_log_le_hyp_1214 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_27396)
  have h_log_le_hyp_1016 : Real.log sc.T ≤ h_step_hyp_47426 := h_log_le_hyp_1214.trans hSt.hT
  have h_eq_hyp_1020 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log val_fld_2864 (by linarith only [h_le_hyp_5430, h_le_hyp_9464, h_le_hyp_11400])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.prop_fld_2204
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ h_step_hyp_47426 := CoreArithmeticNs1832.core_arithmetic_le_lem_384 (by linarith only [h_norm_hyp_30, h_eq_hyp_1020]) (by positivity) hSt.coreArithmeticDef_1150
  have core_arithmetic_mem_lem_832 := CoreArithmeticNs1832.core_arithmetic_le_lem_384 (by linarith only [h_norm_hyp_30, h_log_le_hyp_1214]) (by positivity) hSt.log_le_fld_56
  push_cast at core_arithmetic_mem_lem_832
  have h_le_hyp_2696 : C * 10 ^ 7 ≤ sc.n := by
    linarith only [core_arithmetic_mem_lem_832, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_step_hyp_20200, Nat.cast_nonneg (α := ℝ) coreArithmeticDef_926,
      Nat.cast_nonneg (α := ℝ) cf]
  have h_le_hyp_11316 : (coreArithmeticDef_926 : ℝ) + cf ≤ sc.n := by
    linarith only [core_arithmetic_mem_lem_832, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_step_hyp_20200]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.val_fld_6058
  have h_le_hyp_14512 : η ≤ 1 / 10000 := hSt.step.convex_measure_le_lem_2342
  have h_le_hyp_4440 : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := h_log_height_hyp.trans h_le_hyp_1522
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have h_step_hyp_42952 := CoreArithmeticNs1832.card_eq_lem_532 Φ sc.n
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have h_le_hyp_11728 : (eq : ℝ) * Real.log 2 ≤ Θ := h_step_hyp_12210.trans h_le_hyp_1522
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [val_fld_5610]
  have h_le_hyp_5052 := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := CoreArithmeticNs1832.core_arithmetic_le_lem_1684 hK0 (mul_nonneg (by positivity) h_le_hyp_5052) hsr h_ideal_norm_ideal_ne_zero_hyp_6
  have h_lt_hyp_964 := Real.sqrt_nonneg η
  have h_le_hyp_11792 : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (CoreArithmeticNs1832.core_arithmetic_le_lem_1684 hK0 (mul_nonneg (by positivity) (add_nonneg prop_fld_1244 h_lt_hyp_964)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact h_step_hyp_15468)).1
  have h_mem_hyp_552 : 0 ≤ o₁ sc := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_50810 : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := CoreArithmeticNs1832.core_arithmetic_le_lem_1012 val_fld_5458 hΘ h_le_hyp_13736
  have h_le_hyp_2930 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_hyp_14390 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using h_le_hyp_1720 1 (by norm_num)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_9376 : (sc.n : ℝ) ≤ Θ := h_le_hyp_1174.trans h_le_hyp_1522
  have h_le_hyp_13020 : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (h_norm_hyp_30.trans h_eq_hyp_1020) core_arithmetic_le_lem_1142, hSt.coreArithmeticDef_1150, h_le_hyp_1522]
  have h_le_hyp_9316 : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [h_le_hyp_2696, val_fld_5610, h_le_hyp_9376]
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) val_fld_5458
  have h_le_hyp_1080 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_806 : Real.log sc.T ≤ Θ := h_log_le_hyp_1016.trans h_le_hyp_1522
  have h_le_hyp_6070 : η ≤ 1 := by linarith only [h_le_hyp_14512]
  have h_eq_hyp_7406 := CoreArithmeticNs1832.sqrt_le_lem_40 hη.le h_le_hyp_6070
  have h_step_hyp_61424 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [prop_fld_1244, h_le_hyp_2888, h_lt_hyp_964]
  have h_step_hyp_56530 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine h_eq_hyp_7406.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (h_eq_hyp_7406.trans (by linarith only [prop_fld_1244, h_le_hyp_2888])) (le_mul_of_one_le_left h_step_hyp_61424 (by linarith only [hn2]))
  have h_mem_hyp_734 : o₁ sc ≤ η := CoreArithmeticNs1832.core_arithmetic_le_lem_2968 hη h_le_hyp_4440 h_mem_hyp_552 h_step_hyp_50810
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    CoreArithmeticNs1832.sqrt_le_lem_200 h_le_hyp_9028 (by linarith only [hn2]) (by positivity) hP h_mem_hyp_552 h_step_hyp_50810
  have h_step_hyp_37896 : o₁ sc ≤ 1 := by linarith only [h_mem_hyp_734, h_le_hyp_6070]
  have h_step_hyp_63368 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨val_fld_1682, h_step_hyp_10218, h_le_hyp_606⟩ := CoreArithmeticNs1832.card_le_lem_1118 Φ sc.n h₀ h_step_hyp_26740
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX h_step_hyp_5954 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_14068 h_step_hyp_12692 hD0 h_le_hyp_6236
    h_le_hyp_1724 h_le_hyp_14604 prop_fld_1244 hδ1 h_le_hyp_2888 h_step_hyp_23894 h_lt_hyp_468 h_step_hyp_35664 h_step_hyp_39230 h_step_hyp_12210 h_le_hyp_3394 he'' deriv_card_coeff_prop_lem
  have h_card_le_hyp_20 : ((2 ^ (h₀ + 1) * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [h_step_hyp_42952, pow_succ]; exact CoreArithmeticNs1832.core_arithmetic_le_lem_3416 hΘ (by positivity) hP (by positivity) hM core_arithmetic_le_lem_1142 h_le_hyp_9376
  have h_eq_hyp_622 := MatrixLinearNs1402.pow (j := 40) hx (by norm_num) h_card_le_hyp_20
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have h_step_hyp_61722 : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [val_fld_4958, h_le_hyp_1720 20 (by norm_num), pow_nonneg h_le_hyp_2930 20]
  have h_le_hyp_1678 : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [polynomial_rings_le_lem_644, pow_nonneg h_le_hyp_2930 20]
  have h_le_hyp_13018 : 0 ≤ (convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [val_fld_5610]) infPlaceFinPlaceDiscrDef.le) (by positivity)) (by positivity)) (by linarith only [h_le_hyp_9826]))
  have h_step_hyp_42958 : (convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) ≤ h * Θ ^ 40 := by
    rw [CoreArithmeticNs1832.core_arithmetic_eq_lem_18704, CoreArithmeticNs1832.log_le_lem_710, h_step_hyp_42952]
    exact CoreArithmeticNs1832.convexMeasureDef_34 hΘ val_fld_5610 h_le_hyp_2696 h_le_hyp_9376 (by positivity) hM infPlaceFinPlaceDiscrDef.le hD0 h_le_hyp_6236 h_le_hyp_9826 h_step_hyp_39230
  have h_le_hyp_12368 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_le_hyp_1724) (mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _))
  have h_step_hyp_29202 : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := CoreArithmeticNs1832.core_arithmetic_le_lem_2286 val_fld_5458 hΘ h_le_hyp_13736 h_le_hyp_1724 h_le_hyp_14604
  have h_sqrt_le_hyp_62 : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have h_sqrt_hyp_18 : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := CoreArithmeticNs1832.sqrt_le_lem_166 hP1 hKs
  have h_le_hyp_8160 : e'' ≤ eq := by omega
  have h_log_le_hyp_258 : (e'' : ℝ) * Real.log 2 ≤ h_step_hyp_47426 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_8160) (Real.log_nonneg one_le_two)) h_step_hyp_12210
  obtain ⟨e', h_le_hyp_1266, h_step_hyp_49212, s₂, hA₂⟩ := hS hx h_eq_hyp_622 (fun α => core_arithmetic_prop_lem_1776 hN α) le_rfl h_step_hyp_61722 h_le_hyp_1678
    (by positivity) le_rfl h_le_hyp_13018 h_step_hyp_42958 h_le_hyp_12368 h_step_hyp_29202 h_sqrt_le_hyp_62 h_sqrt_hyp_18 h_log_le_hyp_258 (by omega) h_le_hyp_6706 s₁
  have h_step_hyp_20594 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, h_step_hyp_49212]
  have h_le_hyp_14728 : e' ≤ eq := le_trans h_le_hyp_1266 h_le_hyp_8160
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_14728) (Real.log_nonneg one_le_two)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_log_eq_zero_hyp := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [polynomial_rings_le_lem_644, htT, h_log_le_hyp_806, h_le_hyp_14390, pow_nonneg h_le_hyp_2930 20, pow_nonneg h_le_hyp_2930 40, matrix_linear_exists_lem_1318]))
  have h_le_hyp_12408 : sc.e ≤ (sc.T ^ coreArithmeticDef_926)⁻¹ := he.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_log_le_hyp_722 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) h_step_hyp_20594)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have matrix_linear_eq_lem_13028 : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have h_exp_le_hyp_150 : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.prop_fld_2204 hneq)
    linarith only [mul_le_mul h_exp_le_hyp_150 polynomial_rings_mem_of_mvpoly_poly_lem_170.le (by norm_num) (Nat.cast_nonneg eq)]
  have h_card_eq_hyp_12 : (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (ArtinGaloisNs1314 Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [h_step_hyp_42952]
  have hct := CoreArithmeticNs1832.matrix_linear_le_lem_368 hΘ (by positivity) hM core_arithmetic_le_lem_1142 h_le_hyp_9376 (by positivity) hP polynomial_rings_eq_lem_1442 h_le_hyp_11728
  have h_card_le_hyp_112 : (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_card_eq_hyp_12]; linarith only [hct, h_le_hyp_1720 110 (by norm_num), matrix_linear_exists_lem_1318]
  have h_finrank_hyp_70 : (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans h_card_le_hyp_112 (by linarith only [htT, matrix_linear_exists_lem_1318])
  have h_mem_hyp_4110 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [h_le_hyp_1720 160 (by norm_num), htT, matrix_linear_exists_lem_1318]
  have hdk := CoreArithmeticNs1832.IsHasSumEqPred hΘ (by positivity) hP h_le_hyp_13018 h_step_hyp_42958 h_step_hyp_27396 (h_le_hyp_1720 41 (by norm_num))
  have h_eq_hyp_7622 : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, matrix_linear_exists_lem_1318, h_le_hyp_1080]) infPlaceFinPlaceDiscrDef.le
  have h_eq_hyp_7178 : 2 ^ h₀ * ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have h_step_hyp_61424 : 0 ≤ 2 ^ h₀ * ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_le_hyp_13018 infPlaceFinPlaceDiscrDef.le)
    linarith only [hdk, h_eq_hyp_7622, h_step_hyp_61424]
  have h_mem_hyp_3974 : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, h_le_hyp_11728, h_log_le_hyp_806, val_fld_4958, h_le_hyp_14390, h_le_hyp_1720 20 (by norm_num), h_le_hyp_1720 40 (by norm_num), matrix_linear_exists_lem_1318]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have h_eq_hyp_9468 : (coreArithmeticDef_926 : ℝ) ≤ Θ := by linarith only [h_le_hyp_11316, h_le_hyp_9376, Nat.cast_nonneg (α := ℝ) cf]
  have mvpoly_poly_tot_deg_le_lem_206 : ((coreArithmeticDef_926 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((coreArithmeticDef_926 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [h_eq_hyp_9468, hh₀, hΘ]) h_log_le_hyp_806 h_ne_zero_hyp_1346 (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have h_log_le_hyp_304 : 3 * sc.n * Real.log sc.Y + (coreArithmeticDef_926 + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.coreArithmeticDef_1150, h_le_hyp_1522, mvpoly_poly_tot_deg_le_lem_206, val_fld_4958, h_le_hyp_14390, h_le_hyp_1720 20 (by norm_num), h_le_hyp_1720 40 (by norm_num), h_le_hyp_1720 2 (by norm_num), matrix_linear_exists_lem_1318]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [polynomial_rings_le_lem_644, h_log_le_hyp_806, h_le_hyp_14390, pow_nonneg h_le_hyp_2930 20, pow_nonneg h_le_hyp_2930 40, matrix_linear_exists_lem_1318]
  obtain ⟨s₃, h_exists_hyp_70⟩ := h_step_hyp_18150 h_step_hyp_56632 h_le_hyp_12408 h_log_eq_zero_hyp.1 (fun α => convex_measure_prop_lem_1450 h₀ (fun x => core_arithmetic_prop_lem_1776 hN x) α)
    hN.h_pos hN.prop_fld_2116 h_step_hyp_26740 h_log_le_hyp_722 hqz matrix_linear_eq_lem_13028 h_log_eq_zero_hyp.2 h_card_le_hyp_112 h_step_hyp_6722 h_mem_hyp_4110 h_finrank_hyp_70 h_eq_hyp_7178 h_mem_hyp_3974 h_log_le_hyp_304 hUt s₂
  have h_eq_zero_hyp_82 := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.prop_fld_1494]) le_rfl
    (by linarith only [polynomial_rings_le_lem_644, h_log_le_hyp_806, h_le_hyp_14390, pow_nonneg h_le_hyp_2930 20, pow_nonneg h_le_hyp_2930 40, matrix_linear_exists_lem_1318, h_ne_zero_hyp_1346])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_dvd_hyp_98 : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h_log_exp_le_hyp_4 : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_dvd_hyp_98]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) h_step_hyp_20594) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le core_arithmetic_le_lem_1142, core_arithmetic_le_lem_1142]
  have core_arithmetic_eq_lem_4516 : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [h_dvd_hyp_98]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le core_arithmetic_le_lem_1142, core_arithmetic_le_lem_1142]
  have val_fld_1524 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h_norm_hyp_30 h_ne_zero_hyp_1346]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [h_step_hyp_63368, hq, h_ne_zero_hyp_1346, mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le core_arithmetic_le_lem_1142]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have h_le_hyp_8658 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h_le_hyp_6126 : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [h_le_hyp_6126, h_step_hyp_20594]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left val_fld_1524 (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have h_le_hyp_9868 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_hyp_9028) hN1
  have h_eq_hyp_562 : 1 ≤ N := by exact_mod_cast h_le_hyp_9868
  have h_eq_hyp_5380 : (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right h_step_hyp_10218 polynomial_rings_eq_lem_1442
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ h_le_hyp_9028 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg val_fld_2864.le (1 / 10 ^ 5 : ℝ)]
  have h_step_hyp_47464 : (N * Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact CoreArithmeticNs1832.mvpoly_poly_eq_lem_1152 val_fld_5822 (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) polynomial_rings_eq_lem_1442) h_eq_hyp_5380
  have h_step_hyp_44056 : (N * Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans h_step_hyp_47464 (by linarith only [htT, matrix_linear_exists_lem_1318])
  have h_le_hyp_12420 : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_hyp_14088 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ val_fld_5822
    linarith only [h_le_hyp_1720 160 (by norm_num), htT, matrix_linear_exists_lem_1318, this, h_ne_zero_hyp_2010]
  have h_le_hyp_10864 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := CoreArithmeticNs1832.core_arithmetic_le_lem_1048 hΘ val_fld_5822 hN1
  have h_le_hyp_5794 : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) h_mem_hyp_552
  have h_step_hyp_32550 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := CoreArithmeticNs1832.sqrt_le_lem_170 hP1 hη.le h_step_hyp_56530 hKs hsr hKr h_step_hyp_37896
  have h_le_hyp_6512 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_le_hyp_12368) (Real.rpow_nonneg val_fld_2864.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr val_fld_2864.le))
  have h_step_hyp_22038 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    CoreArithmeticNs1832.core_arithmetic_le_lem_6400 val_fld_5458 hΘ h_le_hyp_13736 h_le_hyp_12368 h_step_hyp_29202
  have h_step_hyp_16176 := ConvexMeasureNs1184.convex_measure_prop_lem_1068 h_step_hyp_56632 h_step_hyp_27396 hSt.val_fld_6058 (hSt.step.convex_measure_le_lem_2342.trans_eq (by norm_num)) h_le_hyp_5794 s₃
  have val_fld_1586 : (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [h_le_hyp_9376, h_le_hyp_9028]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [h_le_hyp_9316]) h3]
    linarith only [h_step_hyp_10218, e1, e2]
  have h_mem_hyp_3704 := CoreArithmeticNs1832.norm_integral_eq_of_measurable_lem val_fld_5458 hΘ hps htT h_le_hyp_9868 hN2 (Nat.cast_nonneg _) val_fld_1586 core_arithmetic_le_lem_1142
    (by linarith only [h_le_hyp_13020, hΘ]) h_le_hyp_5794 h_step_hyp_32550 h_le_hyp_6512 h_step_hyp_22038 h_ne_zero_hyp_1346 h_log_le_hyp_806
  have hlg := CoreArithmeticNs1832.abelian_heights_le_lem_230 val_fld_5458 h_mem_hyp_2814
  have h_eq_hyp_3330 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_hyp_27396 (one_le_pow₀ val_fld_5822))
  have h_step_hyp_10178 : (N : ℝ) * (2 ^ h₀ * ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have h_step_hyp_61424 : 0 ≤ 2 ^ h₀ * ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_le_hyp_13018 infPlaceFinPlaceDiscrDef.le)
    refine CoreArithmeticNs1832.core_arithmetic_le_lem_4268 val_fld_5822 (Nat.cast_nonneg _) h_le_hyp_12420 h_step_hyp_61424 ?_ h_eq_hyp_3330 hlg
    have h_mem_hyp_1858 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, matrix_linear_exists_lem_1318]
    calc _ ≤ (2 ^ h₀ * ((convexMeasureDef_68 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) sc.n) * convexMeasureDef_276 (1 / 20) sc.n * (h_step_hyp_550 + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg h_step_hyp_61424 val_fld_2864.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk val_fld_2864.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_mem_hyp_1858 infPlaceFinPlaceDiscrDef.le) val_fld_2864.le
      _ = h * sc.T ^ 2 := by ring
  have h_mem_hyp_3044 : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le val_fld_1682 (by linarith only [core_arithmetic_le_lem_1142])
    have := mul_nonneg h_le_hyp_5794 (Real.sqrt_nonneg (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, h_le_hyp_6512]
  have h_log_hyp_52 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, h_le_hyp_11728, h_log_le_hyp_806, val_fld_4958, h_le_hyp_14390, h_le_hyp_1720 20 (by norm_num), h_le_hyp_1720 40 (by norm_num), matrix_linear_exists_lem_1318]
  have h_log_hyp_174 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [h_le_hyp_11316, h_le_hyp_9376, Nat.cast_nonneg (α := ℝ) coreArithmeticDef_926]
    have h_le_hyp_13092 : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) h_log_le_hyp_806 h_ne_zero_hyp_1346 (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.coreArithmeticDef_1150, h_le_hyp_1522, h_le_hyp_13092, val_fld_4958, h_le_hyp_14390, h_log_le_hyp_806, h_le_hyp_1720 20 (by norm_num), h_le_hyp_1720 40 (by norm_num),
      h_le_hyp_1720 2 (by norm_num), matrix_linear_exists_lem_1318]
  have h_log_le_hyp_282 : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [polynomial_rings_le_lem_644, h_log_le_hyp_806, h_le_hyp_14390, pow_nonneg h_le_hyp_2930 20, pow_nonneg h_le_hyp_2930 40, matrix_linear_exists_lem_1318, h_ne_zero_hyp_1346]
  have val_fld_1694 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have val_fld_6406 : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this val_fld_6406
  haveI := combinatorics_graph_eq_lem_782 (r := sc.n) h_step_hyp_26740
  haveI : Nonempty (CoreArithmeticStruct498 Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', h_step_hyp_28442⟩ := h_step_hyp_23190 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (MatrixLinearNs2122 + sc.n * h_step_hyp_550 + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    h_step_hyp_56632 hef h_eq_zero_hyp_82.1 (fun α => combinatorics_graph_prop_lem_820 hSt.val_fld_6058 (hSt.step.convex_measure_le_lem_2342.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos h_log_exp_le_hyp_4 hqz matrix_linear_eq_lem_13028 h_eq_zero_hyp_82.2 core_arithmetic_eq_lem_4516 h_le_hyp_8658 h_step_hyp_6722 h_eq_hyp_562 h_step_hyp_47464 h_step_hyp_44056 h_le_hyp_12420 h_le_hyp_14088 h_le_hyp_10864 h_mem_hyp_3704 h_step_hyp_10178 h_mem_hyp_3044 h_log_hyp_52 h_log_hyp_174 h_log_le_hyp_282
    (by rw [CoreArithmeticNs1832.core_arithmetic_eq_lem_18704, CoreArithmeticNs1832.log_le_lem_710, h_step_hyp_42952]
        exact CoreArithmeticNs1832.core_arithmetic_le_lem_3096 hP1 h_le_hyp_9868 hM1 hn2 val_fld_5610 infPlaceFinPlaceDiscrDef hD0 h_norm_le_hyp_112 h_le_hyp_4362 h_le_hyp_9826 h_le_hyp_606 h_eq_hyp_3330 val_fld_1694)
    (CoreArithmeticNs1832.sqrt_le_lem_52 h_le_hyp_9868 val_fld_1682 hn2 (by exact_mod_cast hneq) polynomial_rings_eq_lem_1442 (by linarith only [mul_le_mul_of_nonneg_left h_log_eq_hyp_10.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      h_le_hyp_5794 h_step_hyp_32550 h_le_hyp_6512 h_step_hyp_22038 h_norm_hyp_30 hnn)
    (CoreArithmeticNs1832.sqrt_le_lem_118 val_fld_5458 hΘ h_le_hyp_13736 h_le_hyp_9868 h_le_hyp_1724)
    (CoreArithmeticNs1832.sqrt_le_lem_58 hK0 hP1 hη.le h_step_hyp_56530 hsr h_mem_hyp_552 hOr) s₃ h_step_hyp_16176
  have h_sqrt_le_hyp_20 : o₁ sc ≤ Real.sqrt η := h_mem_hyp_734.trans h_eq_hyp_7406
  have h_le_hyp_5298 : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', convex_measure_prop_lem_32 ?_ ?_ (h_step_hyp_28442 _ (h_exists_hyp_70 _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ h_le_hyp_9028 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ h_le_hyp_9028 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ h_le_hyp_9028 (by norm_num)
    linarith only [a1, a2, a3, h_le_hyp_5298, h_log_le_hyp_806, pow_nonneg h_le_hyp_2930 499]
  · rw [pow_succ]
    exact CoreArithmeticNs1832.sqrt_le_lem_160 hK0 hP1 prop_fld_1244 hη.le h_le_hyp_6070 h_mem_hyp_552 h_sqrt_le_hyp_20

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
