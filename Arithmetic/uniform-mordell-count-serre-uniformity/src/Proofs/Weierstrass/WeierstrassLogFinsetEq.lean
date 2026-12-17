module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 Real WeierstrassCurve

private lemma aux_eq_lem_12578 {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma of_weierstrass_lem_62 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : IsGloballyMinimalInternal W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := aux_eq_lem_12578 (h.pow_right (n := 3)) hΔ.symm hc.symm
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have h_step_22612 : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [h_step_22612, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs aux_sym_6142)

private lemma eq_of_weierstrass_lem_14 {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    aux_sym_5228 W = aux_sym_9553 W.Δ.natAbs := by
  unfold aux_sym_5228 prodDef_40 aux_sym_9553
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_step_3224 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_step_3224 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma aux_eq_lem_11570 (W : WeierstrassCurve ℤ) :
    aux_sym_4971 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [aux_sym_4971, baseChange, map_c₄, map_Δ]

private lemma log_le_lem_812 : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma log_eq_lem_42 {k : ℕ} (hk : 1 ≤ k) :
    log (auxDef_11685 k : ℝ) = 1800 * log 2 + 13 * log k := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by positivity
  rw [auxDef_11685, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem aux_lem_13680 : auxDef_12164 := by
  intro hP hR k hk hG W p hΔ hcop hN hp h_step_39048
  by_contra h_step_34892
  have h_step_8438 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_step_52772 := hR ℚ (W.baseChange ℚ) p h_step_8438 hp (by omega) h_step_34892
  obtain ⟨h_step_3470, h_step_43670⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← aux_eq_lem_11570] at h_step_3470 h_step_43670
  rw [← eq_of_weierstrass_lem_14 hcop] at h_step_3470
  have h_step_40194 := hG W hΔ (of_weierstrass_lem_62 W hcop)
  set N := aux_sym_5228 W
  set j := aux_sym_4971 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_step_6784 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_step_39048
    linarith
  have h_step_52482 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ h_step_40194
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have h_step_14570 := log_le_log h_step_52482 hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at h_step_14570
  have h_step_48463 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have aux_sym_4200 : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [aux_sym_4200, h_step_48463] at h_step_14570
  have aux_sym_10106 := log_le_lem_812
  have h_step_14821 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have aux_sym_6142 : 0 ≤ log (k : ℝ) := log_nonneg aux_sym_6640
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [auxDef_6670, Nat.cast_ofNat] at h_step_52772
    linarith [mul_le_mul_of_nonneg_right h_step_6784 hj0]
  have hlt : (auxDef_11685 k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold auxDef_11685; positivity)) hlt
  rw [log_eq_lem_42 hk] at this
  exact this.not_ge hB

end AuxNs3019.AuxNs4284
