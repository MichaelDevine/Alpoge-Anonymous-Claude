import Proofs.CoreArithmetic.ECoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CombinatoricsGraphNs232

theorem core_arithmetic_eq_lem_7326 : IsCoreArithmeticLePred220 := by
  intro A d n S b C J t hN hB
  have h_le_hyp_14126 := hB.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have h_lt_hyp_600 : (0:ℝ) < J := by linarith
  obtain ⟨_, core_arithmetic_eq_lem_4152, _⟩ := hB.prop_fld_270
  have core_arithmetic_le_lem_1142 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_hyp_9176 : (20:ℝ) ≤ t := by linarith
  have core_arithmetic_eq_lem_1284 : (1:ℝ) ≤ t := by linarith
  have matrix_linear_exists_lem_1318 : (0:ℝ) < t := by linarith
  have h_le_hyp_1952 : t ^ 500 ≤ J := by
    have hb := hB.prop_fld_530
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
      _ ≤ J := hB.prop_fld_18
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos h_lt_hyp_600 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have h_ideal_hyp_148 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466]; norm_num
  have h_le_hyp_9434 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466]; norm_num
  have h_step_hyp_32716 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466, ← Real.rpow_neg h_lt_hyp_1466]; norm_num
  have h_step_hyp_35968 : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466, ← Real.rpow_neg h_lt_hyp_1466]; norm_num
  have h_le_hyp_14146 : (S.CombinatoricsGraphNs470 : ℝ) ≤ w ^ 6 := by
    rw [hN.CombinatoricsGraphNs470, ← h_le_hyp_9434]; exact Nat.floor_le (Real.rpow_nonneg h_lt_hyp_1466 _)
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)) h_le_hyp_1952
  have h_le_hyp_4226 : S.coreArithmeticDef_1400 ≤ 5 * J ^ 5 := by
    have h_le_hyp_668 : (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ J := by
      calc (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_14146 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_ideal_hyp_148
    have hX : S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ t ^ 2 * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul polynomial_rings_eq_lem_2624 h_le_hyp_668 (by positivity) h_lt_hyp_1466
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have h_ideal_ne_zero_hyp : J ≠ 0 := h_lt_hyp_600.ne'
    show 4 * (S.AbelianHeightsNs490 + S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.AbelianHeightsNs490, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have matrix_linear_mem_lem_1702 : S.mvpoly_poly_eq_lem_4 ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [h_step_hyp_32716]
    show Real.sqrt (8 * S.CombinatoricsGraphNs470 * S.η) ≤ _
    rw [hN.η, ← h_ideal_hyp_148]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h_abs_eq_hyp_10 : w ≠ 0 := hw0.ne'
    calc 8 * (S.CombinatoricsGraphNs470 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨h_le_hyp_4226, matrix_linear_mem_lem_1702, ?_⟩
  intro p hp0 hp
  rw [h_step_hyp_35968] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have matrix_linear_prop_lem_1010 : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_9176 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at matrix_linear_prop_lem_1010; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
        _ ≤ J := h_le_hyp_1952
        _ = w ^ 24 := h_ideal_hyp_148.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have h_lt_hyp_1628 : 0 < w ^ 8 := by positivity
  have h_le_hyp_13384 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have h_le_hyp_13866 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have h_mem_hyp_2086 : 0 < q := by positivity
  have h_le_hyp_9888 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have polynomial_rings_eq_lem_774 : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp h_le_hyp_9888⟩ ⟨h_mem_hyp_2086.le, h_le_hyp_9888⟩ hp
  have h_le_hyp_4384 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have h_lt_hyp_1826 : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← h_ideal_hyp_148]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr h_mem_hyp_2086) h_lt_hyp_1826
        _ ≤ t := hB.log_le_lem_222
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos polynomial_rings_eq_lem_774
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 polynomial_rings_eq_lem_774.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ polynomial_rings_eq_lem_774.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA h_mem_hyp_2086.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.artinGaloisDef_1300) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.artinGaloisDef_1300]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have h_ne_hyp_304 : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_4152 matrix_linear_exists_lem_1318.le
    have h_eq_hyp_322 : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left h_eq_hyp_322 h_mem_hyp_2086.le
    have norm_le_lem_540 : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [norm_le_lem_540]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.artinGaloisDef_1300)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ h_lt_hyp_1628 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.artinGaloisDef_1300)) ≤ S.lam / t ^ 6
  have val_fld_4140 : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.artinGaloisDef_1300))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end Arithmetic2.E.CombinatoricsGraphNs232
