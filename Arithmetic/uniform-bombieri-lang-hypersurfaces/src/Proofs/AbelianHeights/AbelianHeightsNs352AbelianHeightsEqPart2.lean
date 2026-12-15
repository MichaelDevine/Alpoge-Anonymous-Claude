module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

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

private lemma log_le_lem_1522 : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma abelian_heights_eq_lem_1120 {k : ℕ} (hk : 1 ≤ k) :
    log (abelianHeightsDef_708 k : ℝ) = 1800 * log 2 + 13 * log k := by
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by positivity
  rw [abelianHeightsDef_708, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem abelian_heights_ne_zero_lem_154 : IsArtinGaloisLePred156 := by
  intro hP hR k hk hG W p hΔ hcop hN hp h_le_hyp_10920
  by_contra h_eq_hyp_6070
  have h_ne_zero_hyp_274 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_step_hyp_59630 := hR ℚ (W.baseChange ℚ) p h_ne_zero_hyp_274 hp (by omega) h_eq_hyp_6070
  obtain ⟨h_integral_hyp_2, h_eq_hyp_7622⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← abelian_heights_eq_lem_2240] at h_integral_hyp_2 h_eq_hyp_7622
  rw [← abelian_heights_eq_of_coprime_lem hcop] at h_integral_hyp_2
  have h_step_hyp_45532 := hG W hΔ (abelian_heights_prop_of_coprime_lem_2 W hcop)
  set N := abelianHeightsDef_422 W
  set j := jInv (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_le_hyp_1826 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_le_hyp_10920
    linarith
  have h_lt_hyp_2154 : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ h_step_hyp_45532
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have h_le_hyp_3986 := log_le_log h_lt_hyp_2154 hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at h_le_hyp_3986
  have h_eq_hyp_8478 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have matrix_linear_eq_lem_5150 : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [matrix_linear_eq_lem_5150, h_eq_hyp_8478] at h_le_hyp_3986
  have core_arithmetic_eq_lem_23628 := log_le_lem_1522
  have h_le_hyp_4054 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have core_arithmetic_exists_lem_758 : 0 ≤ log (k : ℝ) := log_nonneg schemes_curves_mem_lem_272
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [abelianHeightsDef_430, Nat.cast_ofNat] at h_step_hyp_59630
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_1826 hj0]
  have hlt : (abelianHeightsDef_708 k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold abelianHeightsDef_708; positivity)) hlt
  rw [abelian_heights_eq_lem_1120 hk] at this
  exact this.not_ge hB

end Corollaries.AbelianHeightsNs352
