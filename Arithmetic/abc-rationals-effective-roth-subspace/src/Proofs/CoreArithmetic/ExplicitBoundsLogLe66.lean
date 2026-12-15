import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672

open scoped NNReal
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

private lemma log_le_lem_66 {q : ℝ} (polynomial_rings_eq_lem_774 : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have h_step_hyp_41626 : 0 < 1 - q := sub_pos.2 polynomial_rings_eq_lem_774
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h_step_hyp_41626)) h_step_hyp_41626.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ h_step_hyp_41626.ne']; ring
  rw [Real.binEntropy]
  linarith

def IsCoreArithmeticLePred300 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n)
  (b C : ℕ) (J t : ℝ), CardStruct30 S b J t → LogStruct44 n b C S.schemesCurvesDef_788 J t →
  S.coreArithmeticDef_304 ≤ 5 * J ^ 5 ∧ S.coreArithmeticDef_2036 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.primeDef_160 p ≤ S.lam / t ^ 6

theorem core_arithmetic_le_lem_6542 : IsCoreArithmeticLePred300 := by
  intro A d n S b C J t hS hL
  have matrix_eq_zero_lem_168 : (20 : ℝ) ≤ J := hL.prop_fld_718
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.prop_fld_2310.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_le_hyp_6582 : t ^ 500 ≤ J := by
    have hb := hL.prop_fld_910
    exact (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans hL.prop_fld_2026
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans h_le_hyp_6582
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have h_ideal_hyp_148 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466]; norm_num
  have h_step_hyp_31484 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466]; norm_num
  have h_step_hyp_14282 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466, ← Real.rpow_neg h_lt_hyp_1466]; norm_num
  have h_step_hyp_806 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466, ← Real.rpow_neg h_lt_hyp_1466]; norm_num
  have hR : (S.core_arithmetic_le_lem_1038 : ℝ) ≤ w ^ 6 := by
    rw [hS.core_arithmetic_le_lem_1038, ← h_step_hyp_31484]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_le_hyp_668 : (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ J :=
      calc (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_ideal_hyp_148
    have hc : S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ t ^ 2 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 := by
            gcongr; exact hS.schemesCurvesDef_788
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [CoreArithmeticNs1672.coreArithmeticDef_304, hS.abelianHeightsDef_622, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg h_lt_hyp_1466 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [CoreArithmeticNs1672.coreArithmeticDef_2036, hS.η, h_step_hyp_14282, ← h_ideal_hyp_148]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.core_arithmetic_le_lem_1038 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [h_step_hyp_806] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans h_le_hyp_6582
          _ = (w ^ 8) ^ 3 := by rw [← h_ideal_hyp_148]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h_step_hyp_35968 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) core_arithmetic_eq_lem_1284]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have polynomial_rings_eq_lem_1442 : 0 < q := by positivity
    have norm_le_lem_540 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have h_le_hyp_12064 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← h_ideal_hyp_148]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans norm_le_lem_540⟩ ⟨polynomial_rings_eq_lem_1442.le, norm_le_lem_540⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := log_le_lem_66 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) h_le_hyp_12064).trans hL.log_le_lem_222
    have hsum : Real.binEntropy p + p * (n * S.val_fld_5290) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.val_fld_5290]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have core_arithmetic_eq_lem_4152 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.prop_fld_2310.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_4152 polynomial_rings_eq_lem_1442.le]
    rw [CoreArithmeticNs1672.primeDef_160]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.val_fld_5290))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ExplicitBounds
