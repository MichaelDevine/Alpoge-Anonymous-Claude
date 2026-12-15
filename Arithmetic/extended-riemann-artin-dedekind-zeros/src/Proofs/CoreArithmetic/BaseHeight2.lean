module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogSumLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesExpIntegralLe
public import Proofs.CoreArithmetic.CoreArithmeticClassesNsClassesCoreArithmeticIff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs608LogCardLe
public import Proofs.MatrixLinear.MatrixLinearNs680SumLe238
public import Proofs.CoreArithmetic.CoreArithmeticNs2186CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

set_option maxHeartbeats 800000 in
theorem height_2 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∃ C : ℕ, ∀ CoreArithmeticNs3844 : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N → (R : ℝ) ≤ coreArithmeticDef_2856 h * Θ ^ CoreArithmeticNs3844 →
      WittSubspaceNs42 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (Θ ^ (CoreArithmeticNs3844 + C))
        (C * coreArithmeticDef_2856 h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨MatrixLinearNs730, h_le_hyp_2534, hf⟩ := CoreArithmeticClassesNs.log_card_le_lem_216
  obtain ⟨MatrixLinearNs2538, h_step_hyp_31128, hu⟩ := CoreArithmeticNs130.MatrixLinearNs680.matrix_linear_le_lem_2078
  refine ⟨0, fun ce _ LinearRecurrenceNs138 _ => ⟨⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20, fun CoreArithmeticNs3844 => ⟨CoreArithmeticNs3844 + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 h_step_hyp_38796 hR
  have zmodDef_324 : ((⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20 : ℕ) : ℝ) = (⌈MatrixLinearNs730⌉₊ : ℝ) + 18 * (⌈MatrixLinearNs2538⌉₊ : ℝ) + LinearRecurrenceNs138 + 20 := by
    push_cast; ring
  have h_ne_zero_hyp_1842 : MatrixLinearNs730 ≤ (⌈MatrixLinearNs730⌉₊ : ℝ) := Nat.le_ceil MatrixLinearNs730
  have h_le_hyp_5062 : MatrixLinearNs2538 ≤ (⌈MatrixLinearNs2538⌉₊ : ℝ) := Nat.le_ceil MatrixLinearNs2538
  have hn1 : (0 : ℝ) ≤ (⌈MatrixLinearNs730⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈MatrixLinearNs2538⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (LinearRecurrenceNs138 : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_40896 := hS.prop_fld_1402
  rw [zmodDef_324] at h_step_hyp_40896
  have h_le_hyp_4332 : MatrixLinearNs730 ≤ Θ := by linarith
  have h_le_hyp_14258 : 18 * MatrixLinearNs2538 ≤ Θ := by linarith
  have h_le_hyp_808 : (LinearRecurrenceNs138 : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_1720 : ∀ k : ℕ, k ≤ CoreArithmeticNs3844 + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hS.prop_fld_1952
  have h_mem_hyp_2734 : ∀ k : ℕ, k ≤ CoreArithmeticNs3844 + 1300 → sc.T ^ k ≤ sc.T ^ (CoreArithmeticNs3844 + 1300) := fun k hk =>
    pow_le_pow_right₀ val_fld_5822 hk
  have h_eq_hyp_1070 : sc.T ≤ h := (show sc.T ≤ sc.T ^ (CoreArithmeticNs3844 + 1300) by simpa using h_mem_hyp_2734 1 (by omega)).trans hS.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by linarith
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ Θ := hS.log_le_fld_6
  have h_log_le_hyp_514 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_le_hyp_4734
  have h_norm_hyp_30 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)) h_log_hyp_176
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_le_hyp_1720 1 (by omega)
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := h_le_hyp_1720 2 (by omega)
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T := h_le_hyp_1720 3 (by omega)
  have h_le_hyp_9284 : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_le_hyp_3244 : Θ ^ 5 ≤ sc.T := h_le_hyp_1720 5 (by omega)
  have h_ne_zero_hyp_2010 : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (coreArithmeticDef_2856 h : ℝ) = 2 / 5 * h := by
    rw [coreArithmeticDef_2856, Real.coe_toNNReal _ (by positivity)]
  have h_step_hyp_49914 : (1 : ℝ≥0) ≤ coreArithmeticDef_2856 h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have h_le_hyp_8192 : (1 : ℝ) ≤ coreArithmeticDef_2856 h := by exact_mod_cast h_step_hyp_49914
  have h_ne_zero_hyp_1776 : (0 : ℝ) < coreArithmeticDef_2856 h := by linarith
  have h_le_hyp_9760 : (coreArithmeticDef_2856 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_step_hyp_944 : 1 / (coreArithmeticDef_2856 h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_ne_zero_hyp_1776 val_fld_2864, hϖ]; linarith
  have h_step_hyp_18176 : 1 / (coreArithmeticDef_2856 h : ℝ) ≤ 1 := by rw [div_le_one h_ne_zero_hyp_1776]; exact h_le_hyp_8192
  have h_le_hyp_6734 : sc.T ≤ 3 * (coreArithmeticDef_2856 h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := hS.prop_fld_2256
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
  have h_le_hyp_11622 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_step_hyp_32868 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.card_le_lem_534]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_step_hyp_32868
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.prop_fld_498]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_11622
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_log_ne_zero_hyp : Real.log N ≤ Θ := hS.exp_le_lem_612
  have h_ne_zero_hyp_96 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_le_hyp_9056 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  have h_log_le_hyp_646 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_le_hyp_9056
  have h_log_hyp_126 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul h_le_hyp_4042 h_le_hyp_6188 (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have h_eq_hyp_3844 := CoreArithmeticNs2186.core_arithmetic_le_lem_3894 hΘ hn3 h_le_hyp_808 hm1 h_le_hyp_6188 h_le_hyp_2576 h_le_hyp_4042 h_ne_zero_hyp_96 h_log_ne_zero_hyp h_log_le_hyp_646 h_log_hyp_126
  have h_le_hyp_9404 : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (LinearRecurrenceNs138 : ℝ) + 2) h_log_le_hyp_646
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (LinearRecurrenceNs138 : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, h_step_hyp_17474⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have h_step_hyp_2780 : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1 := by
    rw [h_step_hyp_17474]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [h_step_hyp_17474]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1)
  have h_step_hyp_45820 : σ ≤ Θ ^ 3 := by
    rw [h_step_hyp_17474]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt h_eq_hyp_3844
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have h_step_hyp_59844 : σ ≤ sc.T := h_step_hyp_45820.trans h_le_hyp_2042
  have h_le_hyp_1922 : σ ≤ sc.T ^ 2 := h_step_hyp_59844.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have hcard : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ σ ^ 2 := by
    rw [h_step_hyp_2780]
    have := CombinatoricsGraphNs608.log_card_le_lem_154 LinearRecurrenceNs138 𝓔 N hS.m_pos h_le_hyp_11622 h_step_hyp_38796
    linarith
  have h_log_le_hyp_474 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 val_fld_5822)
  have h_log_hyp_352 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) val_fld_2864) (mul_le_mul_of_nonneg_right h_step_hyp_59844 val_fld_2864.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul val_fld_2864.ne' val_fld_2864.ne'
    linarith
  have h_card_lt_hyp : ConvexMeasureStruct30 ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    CoreArithmeticNs2186.exp_eventually_lem_18 h_ne_zero_hyp_2010 h_eq_hyp_1070 ⟨sc.ω, (pow_le_pow_right₀ h_le_hyp_4734 (by omega)).trans hS.prime_val_lt_lem_2.prop_fld_1558⟩
  have prop_fld_2190 : MatrixLinearNs730 * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_le_hyp_4332 (by linarith) (by positivity) (by linarith)
  have h_le_hyp_8794 : 0 ≤ MatrixLinearNs730 * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have h_le_hyp_3122 : MatrixLinearNs730 * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨ArtinGaloisNs912, h_step_hyp_24502⟩ : ∃ ArtinGaloisNs912 : ℝ, ArtinGaloisNs912 = MatrixLinearNs730 * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨CombinatoricsGraphNs140, h_step_hyp_36392⟩ : ∃ CombinatoricsGraphNs140 : ℝ, CombinatoricsGraphNs140 = MatrixLinearNs730 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨coreArithmeticDef_1360, h_step_hyp_57030⟩ : ∃ coreArithmeticDef_1360 : ℝ, coreArithmeticDef_1360 = MatrixLinearNs730 * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have h_le_hyp_6020 : 0 ≤ ArtinGaloisNs912 := by
    rw [h_step_hyp_24502]; exact mul_nonneg (mul_nonneg h_le_hyp_8794 (by linarith)) (by linarith)
  have h_norm_le_hyp_36 : ArtinGaloisNs912 ≤ Θ ^ 7 := by
    rw [h_step_hyp_24502]; exact CoreArithmeticNs2186.core_arithmetic_le_lem_2616 hΘ h_le_hyp_8794 h_le_hyp_3122 (by linarith) h_step_hyp_45820 h_log_le_hyp_474 h_log_hyp_352
  have h_mem_hyp_2646 : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_log_le_hyp_862 : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [h_mem_hyp_2646]; linarith
  have h_eq_hyp_32 : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_norm_le_hyp_38 : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [h_mem_hyp_2646]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left h_eq_hyp_32 (by positivity)
      _ = sc.T ^ 13 := by ring
  have h_le_hyp_5094 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) h_log_le_hyp_862
  have h_step_hyp_25464 : MatrixLinearNs730 * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have h_le_hyp_13344 : 0 ≤ CombinatoricsGraphNs140 := by
    rw [h_step_hyp_36392, mul_assoc]; exact mul_nonneg h_le_hyp_8794 h_le_hyp_5094
  have hDz : CombinatoricsGraphNs140 ≤ sc.T ^ 14 := by
    rw [h_step_hyp_36392]
    calc MatrixLinearNs730 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (MatrixLinearNs730 * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul h_step_hyp_25464 h_norm_le_hyp_38 h_le_hyp_5094 (by positivity)
      _ = sc.T ^ 14 := by ring
  have h_lt_hyp_388 : 0 < sc.T⁻¹ := inv_pos.mpr val_fld_2864
  have h_le_hyp_13038 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
  have h_le_hyp_2180 : 0 ≤ coreArithmeticDef_1360 := by rw [h_step_hyp_57030]; exact mul_nonneg h_le_hyp_8794 h_lt_hyp_388.le
  have h_le_hyp_4536 : coreArithmeticDef_1360 ≤ 1 := by
    rw [h_step_hyp_57030]
    calc MatrixLinearNs730 * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_25464 h_lt_hyp_388.le
      _ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have h_step_hyp_27304 : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := CoreArithmeticNs2186.core_arithmetic_le_lem_2602 h_ne_zero_hyp_2010 h_eq_hyp_1070
  have h_le_hyp_5502 : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ val_fld_5822 (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) h_step_hyp_26740).trans
        (le_mul_of_one_le_left (mul_nonneg infPlaceFinPlaceDiscrDef.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : ConvexMeasureNs188.Node2, WittSubspaceNs42 (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) ArtinGaloisNs912 CombinatoricsGraphNs140 coreArithmeticDef_1360 ∧
      coreArithmeticDef_414 (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) ≤ m * σ := by
    intro v
    rw [h_step_hyp_24502, h_step_hyp_36392, h_step_hyp_57030]
    refine hf w h_card_lt_hyp v (convexMeasureDef_790 𝓔 N) σ hσ1 h_le_hyp_1922 hcard ?_ ?_
    · rw [← h_step_hyp_24502]; exact h_norm_le_hyp_36.trans ((h_le_hyp_1720 7 (by omega)).trans (le_self_pow₀ val_fld_5822 (by norm_num)))
    · rw [← h_step_hyp_36392]; exact hDz.trans (h_le_hyp_5502.trans h_step_hyp_27304)
  have h_step_hyp_19426 : (coreArithmeticDef_2856 h : ℝ) * Θ ^ (⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20) ≤ R := hS.prop_fld_1190
  have h_le_hyp_15074 : Θ ^ 8 ≤ Θ ^ (⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_6736 : Θ ^ 8 ≤ sc.T := h_le_hyp_1720 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20) := one_le_pow₀ h_le_hyp_10286
    exact (one_le_mul_of_one_le_of_one_le h_le_hyp_8192 a).trans h_step_hyp_19426
  have h_le_hyp_8118 : Θ ^ CoreArithmeticNs3844 ≤ sc.T := h_le_hyp_1720 CoreArithmeticNs3844 (by omega)
  have h_le_hyp_1496 : (R : ℝ) / coreArithmeticDef_2856 h ≤ Θ ^ CoreArithmeticNs3844 := by
    rw [div_le_iff₀ h_ne_zero_hyp_1776]; linarith
  have h_le_hyp_12560 : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul h_le_hyp_9760 h_le_hyp_8118 (by positivity) (by linarith))
  have h_log_le_hyp_162 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have h_log_hyp_316 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos infPlaceFinPlaceDiscrDef val_fld_2864).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have h_step_hyp_46352 : (R : ℝ) * Real.log (6 * R) / coreArithmeticDef_2856 h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / coreArithmeticDef_2856 h = (R / coreArithmeticDef_2856 h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (h_le_hyp_1496.trans h_le_hyp_8118) (by linarith) h_log_le_hyp_162 (by linarith)
  have h_lt_hyp_468 : (0 : ℝ) ≤ m * σ := by positivity
  have h_le_hyp_8874 : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have h_le_hyp_6040 : ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := CoreArithmeticNs2186.core_arithmetic_le_lem_4846 h_le_hyp_8874 h_le_hyp_2180 h_le_hyp_4536
  have h_le_hyp_10106 : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul h_le_hyp_6188 h_step_hyp_45820 (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ h_lt_hyp_468 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) = 10 * CombinatoricsGraphNs140 := by
    simp [Fin.sum_univ_three, injAbsDef_2, mvpolyPolyDef_574]; ring
  have h_le_hyp_12354 : MatrixLinearNs2538 ≤ sc.T := by linarith
  have hc1 : (coreArithmeticDef_2856 h : ℝ) * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 2) + 4 ≤ R :=
    CoreArithmeticNs2186.core_arithmetic_le_lem_6734 h_le_hyp_8192 h_le_hyp_6020 h_norm_le_hyp_36 h_le_hyp_2180 h_le_hyp_4536 hΘ h_le_hyp_15074 h_step_hyp_19426
  have norm_le_lem_26 : (R : ℝ) / coreArithmeticDef_2856 h + 4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 10 ≤ sc.T ^ 2 :=
    CoreArithmeticNs2186.core_arithmetic_le_lem_3962 hT (h_le_hyp_1496.trans h_le_hyp_8118) h_norm_le_hyp_36 h_le_hyp_4536 h_le_hyp_6736 hΘ
  have hV : (coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul h_le_hyp_9760 a (by positivity) infPlaceFinPlaceDiscrDef.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : MatrixLinearNs2538 * (∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) +
      coreArithmeticDef_2856 h * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 + R * Real.log (6 * R) / coreArithmeticDef_2856 h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine CoreArithmeticNs2186.core_arithmetic_le_lem_6180 (by linarith) h_le_hyp_12354 hDz hV h_step_hyp_46352 h_norm_le_hyp_38 hT h_step_hyp_26740 ?_ h_step_hyp_27304
    have a : 0 ≤ (coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / coreArithmeticDef_2856 h :=
      div_nonneg (mul_nonneg (by positivity) h_log_le_hyp_162) h_ne_zero_hyp_1776.le
    linarith
  have h_mem_hyp_2336 := (hu w h_card_lt_hyp (coreArithmeticDef_2856 h) h_step_hyp_49914 R (fun v => convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) (fun _ => CombinatoricsGraphNs140)
    h_le_hyp_6020 h_le_hyp_2180 h_lt_hyp_468 (fun _ => h_le_hyp_13344) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 norm_le_lem_26 hc3).1
  have val_fld_2980 : coreArithmeticDef_1360 + sc.T⁻¹ + 1 / (coreArithmeticDef_2856 h : ℝ) ≤ 3 := by linarith
  have h_ne_zero_hyp_1368 : 0 ≤ coreArithmeticDef_1360 + sc.T⁻¹ + 1 / (coreArithmeticDef_2856 h : ℝ) := by
    have : 0 ≤ 1 / (coreArithmeticDef_2856 h : ℝ) := by positivity
    linarith
  have h_cont_hyp_32 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have h_step_hyp_2882 : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [h_cont_hyp_32]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, h_le_hyp_6188, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact CoreArithmeticNs2186.core_arithmetic_le_lem_2616 hΘ (by positivity) a (by linarith) h_step_hyp_45820 h_log_le_hyp_474 h_log_hyp_352
  have h_step_hyp_49308 : MatrixLinearNs2538 * (coreArithmeticDef_1360 + sc.T⁻¹ + 1 / (coreArithmeticDef_2856 h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left val_fld_2980 (by linarith : (0 : ℝ) ≤ MatrixLinearNs2538)
    linarith
  have h_mem_hyp_2630 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [h_cont_hyp_32]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have val_fld_6406 : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
  have h_le_hyp_8984 : 3 * ((R : ℝ) / coreArithmeticDef_2856 h) + MatrixLinearNs2538 * (coreArithmeticDef_1360 + sc.T⁻¹ + 1 / (coreArithmeticDef_2856 h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have h_le_hyp_6664 : 3 * ((R : ℝ) / coreArithmeticDef_2856 h) + MatrixLinearNs2538 * (coreArithmeticDef_1360 + sc.T⁻¹ + 1 / (coreArithmeticDef_2856 h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := h_le_hyp_1720 7 (by omega)
    linarith
  have h_step_hyp_1454 : 0 ≤ ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) := by
    rw [hsum]; linarith
  have h_step_hyp_3686 : ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) +
      MatrixLinearNs2538 * (coreArithmeticDef_2856 h * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 + R * Real.log (6 * R) / coreArithmeticDef_2856 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) ≤
        MatrixLinearNs2538 * ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) :=
      le_mul_of_one_le_left h_step_hyp_1454 h_step_hyp_31128
    have e : MatrixLinearNs2538 * (∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) +
        coreArithmeticDef_2856 h * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 + R * Real.log (6 * R) / coreArithmeticDef_2856 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        MatrixLinearNs2538 * ∑ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * (fun _ : ConvexMeasureNs188.Node2 => CombinatoricsGraphNs140) (injAbsDef_2 i) +
        MatrixLinearNs2538 * (coreArithmeticDef_2856 h * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 + R * Real.log (6 * R) / coreArithmeticDef_2856 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have h_eq_hyp_4572 := PolynomialRingsNs52.log_prop_of_card_lem_4 h_card_lt_hyp ((5 : ℝ≥0) * (m : ℝ≥0)) h_mem_hyp_2630 hσ1 h_le_hyp_1922 hcard h_le_hyp_8984 h_le_hyp_6664 h_step_hyp_3686 h_mem_hyp_2336
  unfold matrix_linear_le_lem_562 MatrixLinearNs2814
  refine PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_eq_hyp_4572 ?_ ?_ ?_
  ·
    have deriv_coeff_nat_deg_le_lem_6 : Θ ^ CoreArithmeticNs3844 * Θ ^ 8 ≤ Θ ^ (CoreArithmeticNs3844 + (⌈MatrixLinearNs730⌉₊ + 18 * ⌈MatrixLinearNs2538⌉₊ + LinearRecurrenceNs138 + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    exact (CoreArithmeticNs2186.core_arithmetic_le_lem_5544 hΘ (one_le_pow₀ h_le_hyp_10286) h_le_hyp_1496 h_step_hyp_49308 h_step_hyp_2882).trans deriv_coeff_nat_deg_le_lem_6
  ·
    obtain ⟨K, h_step_hyp_15468⟩ : ∃ K : ℝ, K = (⌈MatrixLinearNs730⌉₊ : ℝ) + 18 * (⌈MatrixLinearNs2538⌉₊ : ℝ) + LinearRecurrenceNs138 + 20 := ⟨_, rfl⟩
    rw [zmodDef_324, ← h_step_hyp_15468]
    have h_le_hyp_8466 : 18 * MatrixLinearNs2538 ≤ K := by rw [h_step_hyp_15468]; linarith only [h_le_hyp_5062, hn1, hn3]
    have h_le_hyp_11246 : (LinearRecurrenceNs138 : ℝ) + 2 ≤ K := by rw [h_step_hyp_15468]; linarith only [hn1, hn2]
    have h_step_hyp_29048 : (20 : ℝ) ≤ K := by rw [h_step_hyp_15468]; linarith only [hn1, hn2, hn3]
    have h_log_hyp_100 : Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((LinearRecurrenceNs138 : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right h_le_hyp_11246 (by positivity)
      have h2 : ((LinearRecurrenceNs138 : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right h_le_hyp_11246 h_log_le_hyp_646
      linarith
    have h_ne_zero_hyp_280 : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul h_step_hyp_29048 hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) h_log_le_hyp_646
      linarith
    have h_le_hyp_1782 : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_2576 (by linarith)) h_ne_zero_hyp_280
    have h_step_hyp_14410 : (κ : ℝ) * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left h_log_hyp_100 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨MatrixLinearNs1188, h_step_hyp_52890⟩ : ∃ MatrixLinearNs1188 : ℝ, MatrixLinearNs1188 = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← h_step_hyp_52890] at h_step_hyp_14410 h_le_hyp_1782 ⊢
    have h_lt_hyp_1684 : 0 ≤ MatrixLinearNs1188 := by linarith
    have hsq : ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * MatrixLinearNs1188) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left h_step_hyp_14410 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← h_step_hyp_2780] at b
      linarith
    have hP : MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2) ≤ K * coreArithmeticDef_2856 h * m ^ 2 * MatrixLinearNs1188 := by
      have h0 : (0 : ℝ) ≤ coreArithmeticDef_2856 h * ((m : ℝ) ^ 2 * MatrixLinearNs1188) := by positivity
      have h1 : MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) * σ + coreArithmeticDef_1360 + 1) ^ 2) ≤
          MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * (18 * ((m : ℝ) ^ 2 * MatrixLinearNs1188))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq h_ne_zero_hyp_1776.le) (by linarith)
      have h2 : 18 * MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) ^ 2 * MatrixLinearNs1188)) ≤ K * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) ^ 2 * MatrixLinearNs1188)) :=
        mul_le_mul_of_nonneg_right h_le_hyp_8466 h0
      have e1 : MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * (18 * ((m : ℝ) ^ 2 * MatrixLinearNs1188))) = 18 * MatrixLinearNs2538 * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) ^ 2 * MatrixLinearNs1188)) := by
        ring
      have e2 : K * ((coreArithmeticDef_2856 h : ℝ) * ((m : ℝ) ^ 2 * MatrixLinearNs1188)) = K * coreArithmeticDef_2856 h * m ^ 2 * MatrixLinearNs1188 := by ring
      linarith
    have h_le_hyp_8762 : MatrixLinearNs2538 ≤ Θ := by linarith
    have hX1 : MatrixLinearNs2538 * ((R : ℝ) * Real.log (6 * R) / coreArithmeticDef_2856 h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul h_le_hyp_8762 h_step_hyp_46352 (div_nonneg (mul_nonneg (by positivity) h_log_le_hyp_162) h_ne_zero_hyp_1776.le) (by linarith)
    have hX2 : MatrixLinearNs2538 * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul h_le_hyp_8762 h_norm_le_hyp_38 h_le_hyp_5094 (by linarith)
    rw [hsum]
    exact CoreArithmeticNs2186.polynomial_rings_prop_lem_648 hDz hP hX1 hX2 h_norm_le_hyp_38 prop_fld_1586 hT (h_mem_hyp_2734 15 (by omega))
  ·
    rw [h_step_hyp_57030, h_cont_hyp_32]
    exact CoreArithmeticNs2186.norm_sum_le_of_card_lem_4 hΘ val_fld_2864 (by rw [← pow_mul]; exact h_le_hyp_1720 200 (by omega)) (by linarith)
      (by linarith) h_le_hyp_6188 h_le_hyp_8794 prop_fld_2190 h_ne_zero_hyp_1776 h_le_hyp_6734

end ArtinDedekindLSeries.Base
