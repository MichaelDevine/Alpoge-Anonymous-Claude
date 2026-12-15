module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

open Classical

theorem core_arithmetic_le_lem_6124 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem log_exists_lem_14 (IsMatrixLinearEqPred1664 convexMeasureDef_830 : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : CoreArithmeticNs3364) (h η ε₁ : ℝ) (r κ h_le_hyp_672 M : ℕ),
    LogStruct c Θ sc h η M → M = h_le_hyp_672 * κ * (r + 1) → 1 ≤ r → 1 ≤ h_le_hyp_672 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ IsMatrixLinearEqPred1664 ∧ (κ : ℝ) ≤ max Θ IsMatrixLinearEqPred1664 ∧ ε₁⁻¹ ≤ max Θ IsMatrixLinearEqPred1664 ∧ Real.log sc.Y ≤ max Θ IsMatrixLinearEqPred1664 ∧ 100 ≤ max Θ IsMatrixLinearEqPred1664 ∧
      (IsMatrixLinearEqPred1664 : ℝ) ≤ max Θ IsMatrixLinearEqPred1664 ∧ max Θ IsMatrixLinearEqPred1664 ^ convexMeasureDef_830 ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ IsMatrixLinearEqPred1664 ^ IsMatrixLinearEqPred1664 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (h_le_hyp_672 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(IsMatrixLinearEqPred1664 + 1) * (convexMeasureDef_830 + IsMatrixLinearEqPred1664 + 1) + 3001, fun c hc Θ sc h η ε₁ r κ h_le_hyp_672 M hS hM hr h_ne_zero_hyp_784 hε0 prop_fld_734 h_le_hyp_13772 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_exp_le_hyp_2 : Θ ^ c ≤ sc.T := hS.pow_le
  have h_step_hyp_20686 : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ h_le_hyp_10286 hn).trans h_exp_le_hyp_2
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ h_le_hyp_10286).trans h_exp_le_hyp_2
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_step_hyp_20686 1 (by omega)
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_mem_hyp_2814 : sc.T ≤ h := h_step_hyp_26376.trans hh
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_step_hyp_48100 : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 prop_fld_734
    simpa using this
  have h_le_hyp_2576 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have h_lt_hyp_2114 : 0 < h_le_hyp_672 * κ := Nat.mul_pos (by omega) (by omega)
  have h_le_hyp_7208 : κ ≤ M := by
    rw [hM]
    calc κ ≤ h_le_hyp_672 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ h_le_hyp_672 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) h_lt_hyp_2114
  have h_le_hyp_11278 : h_le_hyp_672 ≤ M := by
    rw [hM]
    calc h_le_hyp_672 ≤ h_le_hyp_672 * κ := Nat.le_mul_of_pos_right h_le_hyp_672 (by omega)
      _ ≤ h_le_hyp_672 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_card_le_hyp_364 : (M : ℝ) ≤ Θ := hS.names
  have h_le_hyp_2382 : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) h_card_le_hyp_364
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_hyp_7208) h_card_le_hyp_364
  have h_le_hyp_1174 : (h_le_hyp_672 : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_hyp_11278) h_card_le_hyp_364
  have h_step_hyp_60258 : Θ ≤ max Θ (IsMatrixLinearEqPred1664 : ℝ) := le_max_left _ _
  have h_sum_mem_hyp_120 : (IsMatrixLinearEqPred1664 : ℝ) ≤ max Θ (IsMatrixLinearEqPred1664 : ℝ) := le_max_right _ _
  have h_step_hyp_43678 : 0 ≤ max Θ (IsMatrixLinearEqPred1664 : ℝ) := by linarith
  have h_le_hyp_9726 : (IsMatrixLinearEqPred1664 : ℝ) ≤ Θ ^ (IsMatrixLinearEqPred1664 + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (IsMatrixLinearEqPred1664 + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (IsMatrixLinearEqPred1664 : ℝ) := Nat.cast_nonneg IsMatrixLinearEqPred1664
    nlinarith
  have h_le_hyp_14926 : Θ ≤ Θ ^ (IsMatrixLinearEqPred1664 + 1) := by simpa using pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ IsMatrixLinearEqPred1664 + 1 by omega)
  have h_le_hyp_1262 : max Θ (IsMatrixLinearEqPred1664 : ℝ) ≤ Θ ^ (IsMatrixLinearEqPred1664 + 1) := max_le h_le_hyp_14926 h_le_hyp_9726
  have h_exists_hyp_204 : ∀ n : ℕ, n ≤ convexMeasureDef_830 + IsMatrixLinearEqPred1664 + 1 → max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ n ≤ (Θ ^ (IsMatrixLinearEqPred1664 + 1)) ^ n := pow_le_pow_left₀ h_step_hyp_43678 h_le_hyp_1262 n
      _ = Θ ^ ((IsMatrixLinearEqPred1664 + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := h_step_hyp_20686 _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have diff_on_diff_exists_lem_8 : Real.log sc.Y ≤ max Θ (IsMatrixLinearEqPred1664 : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.prop_fld_2204
      have := hS.coreArithmeticDef_1150
      nlinarith
  have val_fld_6406 : 2 * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 ≤ sc.T := by
    calc 2 * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 ≤ max Θ (IsMatrixLinearEqPred1664 : ℝ) * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 := by gcongr; linarith
      _ = max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ (IsMatrixLinearEqPred1664 + 1) := by ring
      _ ≤ sc.T := h_exists_hyp_204 _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 := by
      have := pow_nonneg h_step_hyp_43678 IsMatrixLinearEqPred1664
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (IsMatrixLinearEqPred1664 : ℝ) ^ IsMatrixLinearEqPred1664 ≤ sc.T / 2 by linarith) infPlaceFinPlaceDiscrDef
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) infPlaceFinPlaceDiscrDef
    nlinarith
  have h_le_hyp_5018 : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact h_step_hyp_20686 _ (by omega)
  have h_le_hyp_2936 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact h_step_hyp_20686 _ (by omega)
  have h_step_hyp_17010 := core_arithmetic_le_lem_6124 (by positivity) (by norm_num) h_le_hyp_5018
  have h_eq_hyp_1202 := core_arithmetic_le_lem_6124 (by positivity) (by norm_num) h_le_hyp_2936
  push_cast at h_step_hyp_17010 h_eq_hyp_1202
  refine ⟨h_le_hyp_2382.trans h_step_hyp_60258, h_le_hyp_4042.trans h_step_hyp_60258, h_le_hyp_13772.trans h_step_hyp_60258, diff_on_diff_exists_lem_8, hΘ.trans h_step_hyp_60258, h_sum_mem_hyp_120, h_exists_hyp_204 convexMeasureDef_830 (by omega), hR,
    h_le_hyp_2382.trans prop_fld_1586, h_le_hyp_1174.trans prop_fld_1586, h_le_hyp_2576, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have h_norm_sum_le_hyp_6 : 2 * Θ ≤ Θ * Θ := by nlinarith
    have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul h_card_le_hyp_364 h_norm_sum_le_hyp_6 (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := h_eq_hyp_1202

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
