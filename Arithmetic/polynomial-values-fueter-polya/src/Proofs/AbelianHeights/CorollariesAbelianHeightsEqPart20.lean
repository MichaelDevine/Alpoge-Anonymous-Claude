module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private lemma abelian_heights_eq_of_coprime_lem_6 {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma abelian_heights_prop_of_coprime_lem_2 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : IsGloballyMinimal W := by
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
  obtain ⟨k, hk⟩ := abelian_heights_eq_of_coprime_lem_6 (h.pow_right (n := 3)) hΔ.symm hc.symm
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have h_step_hyp_25576 : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [h_step_hyp_25576, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs core_arithmetic_exists_lem_758)

private lemma abelian_heights_eq_of_coprime_lem {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    abelianHeightsDef_422 W = naturalRadical W.Δ.natAbs := by
  unfold abelianHeightsDef_422 prodDef_90 naturalRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_not_hyp_16 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_not_hyp_16 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma abelian_heights_eq_lem_2240 (W : WeierstrassCurve ℤ) :
    jInv (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

theorem abelian_heights_eq_lem_1476 : IsAbelianHeightsEqPred1066 := by
  intro hP hR hG
  obtain ⟨LinearRecurrenceNs138, hCs⟩ := hR
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  refine ⟨⌈exp (2 * log (max C 1) + 14 * LinearRecurrenceNs138)⌉₊ + 1,
    fun W p hΔ hcop hN hp h_le_hyp_10920 ↦ ?_⟩
  by_contra h_eq_hyp_6070
  have h_ne_zero_hyp_274 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_step_hyp_59630 := hCs ℚ (W.baseChange ℚ) p h_ne_zero_hyp_274 hp (by omega) h_eq_hyp_6070
  obtain ⟨h_integral_hyp_2, h_eq_hyp_7622⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← abelian_heights_eq_lem_2240] at h_integral_hyp_2 h_eq_hyp_7622
  rw [← abelian_heights_eq_of_coprime_lem hcop] at h_integral_hyp_2
  have h_step_hyp_45532 := hC W hΔ (abelian_heights_prop_of_coprime_lem_2 W hcop)
  set N := abelianHeightsDef_422 W
  set j := jInv (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_le_hyp_1826 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_le_hyp_10920
    linarith
  have h_lt_hyp_2154 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤ max C 1 * (N : ℝ) ^ (6 + 1 / 2 : ℝ) := by
    refine le_trans ?_ (h_step_hyp_45532.trans (by gcongr; exact le_max_left _ _))
    rw [abs_pow]
    exact_mod_cast max_le_max_right _ (le_max_left _ _)
  have h_le_hyp_3986 := log_le_log h_lt_hyp_2154 hM
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at h_le_hyp_3986
  have hB : log N ≤ 2 * log (max C 1) + 14 * LinearRecurrenceNs138 := by
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_1826 hj0]
  have hlt : exp (2 * log (max C 1) + 14 * LinearRecurrenceNs138) < N := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN
  exact (lt_log_iff_exp_lt (by positivity)).mpr hlt |>.not_ge hB

end Corollaries
