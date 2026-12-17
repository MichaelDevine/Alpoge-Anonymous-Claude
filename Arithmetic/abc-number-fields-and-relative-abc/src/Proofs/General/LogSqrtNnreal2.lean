import Proofs.Topology.ZmodPrimeFilter16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs1686

theorem aux_lem_9434 : auxDef_6156 := by
  intro A d n S b C J t hN hB
  have h_step_51051 := hB.aux_sym_1946
  have h_step_35628 : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have h_step_15765 : (0:ℝ) < J := by linarith
  obtain ⟨_, aux_sym_1982, _⟩ := hB.fld_360
  have aux_sym_1930 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_32704 : (20:ℝ) ≤ t := by linarith
  have aux_sym_799 : (1:ℝ) ≤ t := by linarith
  have aux_sym_9449 : (0:ℝ) < t := by linarith
  have h_step_7192 : t ^ 500 ≤ J := by
    have hb := hB.fld_723
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ aux_sym_799 (by omega)
      _ ≤ J := hB.fld_24
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos h_step_15765 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have h_step_54908 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628]; norm_num
  have h_step_33581 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628]; norm_num
  have h_step_28833 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have h_step_31734 : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have h_step_51115 : (S.aux_sym_4644 : ℝ) ≤ w ^ 6 := by
    rw [hN.aux_sym_4644, ← h_step_33581]; exact Nat.floor_le (Real.rpow_nonneg h_step_35628 _)
  have aux_sym_4050 : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ aux_sym_799 (by norm_num)) h_step_7192
  have h_step_15434 : S.aux_sym_5341 ≤ 5 * J ^ 5 := by
    have h_step_2433 : (S.aux_sym_4644 : ℝ) ^ 2 ≤ J := by
      calc (S.aux_sym_4644 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_51115 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_step_54908
    have hX : S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ t ^ 2 * (S.aux_sym_4644 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul aux_sym_4050 h_step_2433 (by positivity) h_step_35628
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have h_step_9750 : J ≠ 0 := h_step_15765.ne'
    show 4 * (S.aux_sym_9049 + S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.aux_sym_9049, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have aux_sym_6778 : S.aux_sym_79 ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [h_step_28833]
    show Real.sqrt (8 * S.aux_sym_4644 * S.η) ≤ _
    rw [hN.η, ← h_step_54908]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h_step_15790 : w ≠ 0 := hw0.ne'
    calc 8 * (S.aux_sym_4644 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨h_step_15434, aux_sym_6778, ?_⟩
  intro p hp0 hp
  rw [h_step_31734] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have aux_sym_4785 : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_32704 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at aux_sym_4785; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
        _ ≤ J := h_step_7192
        _ = w ^ 24 := h_step_54908.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have h_step_39501 : 0 < w ^ 8 := by positivity
  have h_step_48225 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ aux_sym_799
  have h_step_50152 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have h_step_27044 : 0 < q := by positivity
  have h_step_35267 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have aux_sym_1386 : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp h_step_35267⟩ ⟨h_step_27044.le, h_step_35267⟩ hp
  have h_step_16007 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have h_step_44071 : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← h_step_54908]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr h_step_27044) h_step_44071
        _ ≤ t := hB.aux_sym_1586
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos aux_sym_1386
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 aux_sym_1386.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ aux_sym_1386.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA h_step_27044.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.aux_sym_8911) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.aux_sym_8911]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have h_step_36891 : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left aux_sym_1982 aux_sym_9449.le
    have h_step_2030 : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left h_step_2030 h_step_27044.le
    have aux_sym_5010 : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [aux_sym_5010]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.aux_sym_8911)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ h_step_39501 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.aux_sym_8911)) ≤ S.lam / t ^ 6
  have aux_sym_6910 : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.aux_sym_8911))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end aux_sym_5167.E.AuxNs1686
