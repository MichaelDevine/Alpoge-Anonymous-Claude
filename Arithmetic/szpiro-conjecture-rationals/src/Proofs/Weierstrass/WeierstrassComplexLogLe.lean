module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7
import Proofs.Matrix.MatrixLinIndepLinearMapEq2
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AuxNs3019

open Real CongruenceSubgroup

private lemma le_of_weierstrass_lem_7 (W : WeierstrassCurve ℤ) : 1 ≤ aux_sym_5228 W := by
  unfold aux_sym_5228 prodDef_40
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma log_le_lem_736 : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma log_le_lem_157 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_27883 : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have h_step_14570 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have h_step_33088 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have aux_sym_5417 : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) h_step_27883
  have h_step_21241 := log_le_lem_736
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have aux_sym_5406 : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul h_step_27883 aux_sym_5406 (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma aux_eq_lem_2105 {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem aux_lem_24053 (hD : weierstrassComplexLogDef) (hS : weierstrassComplexDef_35) : weierstrassLogDef_4 := by
  intro h_step_19776 ε K hε h_step_55810 hK aux_sym_1276 W hΔ aux_sym_2099
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := h_step_19776 W hΔ
  have h_step_29128 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := aux_lem_12242 _ h_step_29128
  have h_step_6957 : weierstrassComplexDef_33 W L f := ⟨hΔ, aux_sym_2099, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, aux_sym_8921, h_step_19628⟩ := hD W L M f h_step_6957
  refine ⟨L, M, f, c, D, h_step_6957, hdvd, hc, hper, aux_sym_8921, ?_⟩
  set N := aux_sym_5228 W
  have hN : 1 ≤ N := le_of_weierstrass_lem_7 W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have h_step_21305 := log_le_lem_157 hM hN hMN
  set S := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have aux_sym_5102 := hS ε K hε h_step_55810 hK aux_sym_1276 W hΔ aux_sym_2099
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ aux_sym_7981 ε K N ^ 2 := by
    rw [aux_eq_lem_2105 hS0]
    exact pow_le_pow_left₀ hr0 aux_sym_5102 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := h_step_19628
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * aux_sym_7981 ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * aux_sym_7981 ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * aux_sym_7981 ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end AuxNs3019
