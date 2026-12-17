module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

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

theorem aux_lem_14881 : auxDef_12863 := by
  intro hP hR hG
  obtain ⟨aux_sym_8737, hCs⟩ := hR
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  refine ⟨⌈exp (2 * log (max C 1) + 14 * aux_sym_8737)⌉₊ + 1,
    fun W p hΔ hcop hN hp h_step_39048 ↦ ?_⟩
  by_contra h_step_34892
  have h_step_8438 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_step_52772 := hCs ℚ (W.baseChange ℚ) p h_step_8438 hp (by omega) h_step_34892
  obtain ⟨h_step_3470, h_step_43670⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← aux_eq_lem_11570] at h_step_3470 h_step_43670
  rw [← eq_of_weierstrass_lem_14 hcop] at h_step_3470
  have h_step_40194 := hC W hΔ (of_weierstrass_lem_62 W hcop)
  set N := aux_sym_5228 W
  set j := aux_sym_4971 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_step_6784 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_step_39048
    linarith
  have h_step_52482 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤ max C 1 * (N : ℝ) ^ (6 + 1 / 2 : ℝ) := by
    refine le_trans ?_ (h_step_40194.trans (by gcongr; exact le_max_left _ _))
    rw [abs_pow]
    exact_mod_cast max_le_max_right _ (le_max_left _ _)
  have h_step_14570 := log_le_log h_step_52482 hM
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at h_step_14570
  have hB : log N ≤ 2 * log (max C 1) + 14 * aux_sym_8737 := by
    linarith [mul_le_mul_of_nonneg_right h_step_6784 hj0]
  have hlt : exp (2 * log (max C 1) + 14 * aux_sym_8737) < N := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN
  exact (lt_log_iff_exp_lt (by positivity)).mpr hlt |>.not_ge hB

end AuxNs3019
