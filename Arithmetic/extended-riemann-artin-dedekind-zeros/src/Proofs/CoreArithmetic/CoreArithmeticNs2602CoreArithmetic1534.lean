module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Proofs.CoreArithmetic.CoreArithmeticNs2602ExpLe590

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs2602

theorem core_arithmetic_prop_lem_1534 {β MatrixLinearNs298 MvpolyPolyStruct30 T val_fld_6330 η t PolynomialRingsNs1260 h_step_hyp_45320 lo hi k Or ny h_step_hyp_52440 h_norm_hyp_24 ε matrix_linear_mem_lem_2394 : ℝ}
    (hβ : 0 < β) (h_measurable_hyp_14 : β ≤ MatrixLinearNs298) (h_le_hyp_776 : 1 ≤ MvpolyPolyStruct30) (hT : 100 ≤ T) (hθ₀ : 0 ≤ val_fld_6330) (hX : val_fld_6330 + T⁻¹ < 1)
    (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 50) (h_mem_hyp_58 : η⁻¹ ≤ MvpolyPolyStruct30)
    (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ β * MvpolyPolyStruct30) (h_le_hyp_12104 : 0 ≤ PolynomialRingsNs1260) (hPb : PolynomialRingsNs1260 ≤ MvpolyPolyStruct30 ^ 3) (h_le_hyp_4522 : 0 ≤ h_step_hyp_45320) (h_le_hyp_7020 : h_step_hyp_45320 ≤ MvpolyPolyStruct30 ^ 3)
    (h_le_hyp_15048 : 0 ≤ lo) (hlo : h_step_hyp_45320 * lo ≤ β * MvpolyPolyStruct30) (h_lt_hyp_202 : 0 ≤ hi) (hhi : hi ≤ β * MvpolyPolyStruct30) (hk : 0 ≤ k)
    (hOr : Or = k * MatrixLinearNs298 * (hi * val_fld_6330 + β * T ^ 2 * T ^ (-8 : ℤ)))
    (h_eq_hyp_786 : 0 ≤ ny) (hny : ny ^ 2 ≤ MvpolyPolyStruct30) (h_le_hyp_9282 : 0 ≤ h_step_hyp_52440) (h_ne_zero_hyp_980 : h_step_hyp_52440 ^ 2 ≤ MvpolyPolyStruct30) (h_le_hyp_11812 : 0 ≤ h_norm_hyp_24) (h_norm_lt_hyp_62 : h_norm_hyp_24 ≤ 2 * MvpolyPolyStruct30)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (h_step_hyp_46588 : matrix_linear_mem_lem_2394 = h_step_hyp_45320 * (lo * val_fld_6330 + 20 * β * T ^ (-20 : ℤ) + Or / (k * MatrixLinearNs298)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * MatrixLinearNs298 ^ 2)) :
    t * val_fld_6330 + PolynomialRingsNs1260 * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * h_step_hyp_52440 + ε * ny) +
        h_norm_hyp_24 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (matrix_linear_mem_lem_2394 + t * h_step_hyp_52440 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / MatrixLinearNs298))) ≤
      ε * (100 * MvpolyPolyStruct30 ^ 6 * (val_fld_6330 + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have val_fld_2864 : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have witt_subspace_eq_lem_2668 : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have core_arithmetic_eq_lem_2660 : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have artin_galois_ne_zero_lem_586 : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have core_arithmetic_eq_lem_18972 : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [witt_subspace_eq_lem_2668]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [core_arithmetic_eq_lem_18972] at hOr
  rw [witt_subspace_eq_lem_2668, artin_galois_ne_zero_lem_586] at h_step_hyp_46588
  rw [witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660, artin_galois_ne_zero_lem_586]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr val_fld_2864
  generalize T⁻¹ = s at hs0 hX hOr h_step_hyp_46588 ⊢
  have hu0 : 0 < val_fld_6330 + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (val_fld_6330 + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have h_step_hyp_35968 : w ^ 8 = val_fld_6330 + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have core_arithmetic_exists_lem_718 : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have h_step_hyp_21354 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : val_fld_6330 + s ≤ w ^ 4 := by
    rw [← h_step_hyp_35968]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, h_step_hyp_60864⟩ := exp_le_lem_590 h_lt_hyp_1032 hη h_mem_hyp_58
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h_le_hyp_12778 : β ≤ 2 * MvpolyPolyStruct30 * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right h_step_hyp_60864 hβ.le]
  have h_le_hyp_1696 : ny ≤ MvpolyPolyStruct30 := artin_galois_le_lem_3394 h_eq_hyp_786 h_le_hyp_776 hny
  have h_step_hyp_21442 : h_step_hyp_52440 ≤ MvpolyPolyStruct30 := artin_galois_le_lem_3394 h_le_hyp_9282 h_le_hyp_776 h_ne_zero_hyp_980
  have h_det_hyp_82 : hi * val_fld_6330 + β * s ^ 6 ≤ β * MvpolyPolyStruct30 * (val_fld_6330 + s) := by
    have h1 : hi * val_fld_6330 ≤ β * MvpolyPolyStruct30 * val_fld_6330 := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * MvpolyPolyStruct30 := le_mul_of_one_le_right (by positivity) h_le_hyp_776
    linarith
  obtain ⟨h_le_hyp_658, h_le_hyp_6112, -, h_le_hyp_4382, h_le_hyp_14600, h_le_hyp_2782⟩ :=
    core_arithmetic_le_lem_3110 hβ h_measurable_hyp_14 h_le_hyp_776 hk hu0 h_step_hyp_35968 (by positivity) h_det_hyp_82 hOr
  subst h_step_hyp_46588
  exact core_arithmetic_prop_lem_1666 hβ h_le_hyp_776 hs0 hθ₀ hX hw0.le huw h_step_hyp_21354 core_arithmetic_exists_lem_718 hε0 h_le_hyp_12778 matrix_linear_exists_lem_1318 ht hPb h_le_hyp_7020 hlo h_eq_hyp_786 h_le_hyp_1696
    h_le_hyp_9282 h_step_hyp_21442 h_norm_lt_hyp_62 h_le_hyp_658 h_le_hyp_6112 h_le_hyp_4382 h_le_hyp_14600 h_le_hyp_2782

end ArtinDedekindLSeries.ArtinGaloisNs66.CoreArithmeticNs2602
