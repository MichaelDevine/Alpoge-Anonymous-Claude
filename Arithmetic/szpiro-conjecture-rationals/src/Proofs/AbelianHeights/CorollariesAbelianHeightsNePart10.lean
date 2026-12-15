module
public import Proofs.AbelianHeights.CorollariesSizeRoot
import Proofs.ZetaLSeries.CorollariesZetaLseriesEqPart3
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Corollaries

open Real CongruenceSubgroup

private lemma abelian_heights_ne_zero_lem_74 (W : WeierstrassCurve ℤ) : 1 ≤ abelianHeightsDef_422 W := by
  unfold abelianHeightsDef_422 prodDef_90
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma abelian_heights_le_lem_988 : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma abelian_heights_le_lem_254 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_7792 : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have h_le_hyp_3986 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have h_log_le_hyp_632 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have diff_on_diff_exists_lem_8 : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) h_le_hyp_7792
  have h_dvd_hyp_98 := abelian_heights_le_lem_988
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul h_le_hyp_7792 deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma abelian_heights_eq_lem_370 {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem abelian_heights_eq_lem_2326 (hD : IsAbelianHeightsExistsPred32) (hS : IsAbelianHeightsNeZeroPred92) : IsAbelianHeightsExistsPred146 := by
  intro h_step_hyp_22364 ε K hε h_le_hyp_15370 hK log_height_abs_le_lem W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := h_step_hyp_22364 W hΔ
  have h_step_hyp_33052 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := zeta_lseries_eq_lem_36 _ h_step_hyp_33052
  have h_mem_hyp_568 : IsAbelianHeightsPropPred32 W L f := ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, IsPolyCoeffNatDegLePred6, h_prod_le_hyp_10⟩ := hD W L M f h_mem_hyp_568
  refine ⟨L, M, f, c, D, h_mem_hyp_568, hdvd, hc, hper, IsPolyCoeffNatDegLePred6, ?_⟩
  set N := abelianHeightsDef_422 W
  have hN : 1 ≤ N := abelian_heights_ne_zero_lem_74 W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have h_step_hyp_24042 := abelian_heights_le_lem_254 hM hN hMN
  set S := normDef (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := hS ε K hε h_le_hyp_15370 hK log_height_abs_le_lem W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ sizeRoot ε K N ^ 2 := by
    rw [abelian_heights_eq_lem_370 hS0]
    exact pow_le_pow_left₀ hr0 witt_subspace_prop_of_mvpoly_poly_lem_138 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := h_prod_le_hyp_10
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * sizeRoot ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end Corollaries
