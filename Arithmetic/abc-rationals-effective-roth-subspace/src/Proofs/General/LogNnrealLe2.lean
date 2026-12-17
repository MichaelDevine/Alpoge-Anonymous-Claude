import Proofs.Metric.ZmodDistLogDefs2

open scoped NNReal
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

private lemma log_le_lem_24 {q : ℝ} (aux_sym_1386 : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have h_step_36723 : 0 < 1 - q := sub_pos.2 aux_sym_1386
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h_step_36723)) h_step_36723.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ h_step_36723.ne']; ring
  rw [Real.binEntropy]
  linarith

def auxDef_8487 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n)
  (b C : ℕ) (J t : ℝ), CardStruct S b J t → LogStruct7 n b C S.aux_sym_9884 J t →
  S.auxDef_1307 ≤ 5 * J ^ 5 ∧ S.auxDef_9810 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.auxDef_8258 p ≤ S.lam / t ^ 6

theorem aux_lem_31996 : auxDef_8487 := by
  intro A d n S b C J t hS hL
  have aux_sym_5952 : (20 : ℝ) ≤ J := hL.fld_979
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.fld_2889.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_23576 : t ^ 500 ≤ J := by
    have hb := hL.fld_1177
    exact (pow_le_pow_right₀ aux_sym_799 (by omega)).trans hL.fld_2533
  have aux_sym_4050 : t ^ 2 ≤ J := (pow_le_pow_right₀ aux_sym_799 (by norm_num)).trans h_step_23576
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have h_step_54908 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628]; norm_num
  have h_step_27776 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628]; norm_num
  have h_step_12588 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have h_step_666 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628, ← Real.rpow_neg h_step_35628]; norm_num
  have hR : (S.aux_sym_1745 : ℝ) ≤ w ^ 6 := by
    rw [hS.aux_sym_1745, ← h_step_27776]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_step_2433 : (S.aux_sym_1745 : ℝ) ^ 2 ≤ J :=
      calc (S.aux_sym_1745 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_step_54908
    have hc : S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ t ^ 2 * (S.aux_sym_1745 : ℝ) ^ 2 := by
            gcongr; exact hS.aux_sym_9884
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [AuxNs2854.auxDef_1307, hS.aux_sym_8016, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg h_step_35628 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [AuxNs2854.auxDef_9810, hS.η, h_step_12588, ← h_step_54908]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.aux_sym_1745 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [h_step_666] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ aux_sym_799 (by norm_num)).trans h_step_23576
          _ = (w ^ 8) ^ 3 := by rw [← h_step_54908]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h_step_31734 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) aux_sym_799]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have aux_sym_2439 : 0 < q := by positivity
    have aux_sym_5010 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have h_step_43330 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← h_step_54908]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans aux_sym_5010⟩ ⟨aux_sym_2439.le, aux_sym_5010⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := log_le_lem_24 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) h_step_43330).trans hL.aux_sym_1586
    have hsum : Real.binEntropy p + p * (n * S.fld_2324) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.fld_2324]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have aux_sym_1982 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.fld_2889.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left aux_sym_1982 aux_sym_2439.le]
    rw [AuxNs2854.auxDef_8258]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.fld_2324))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end aux_sym_4781
