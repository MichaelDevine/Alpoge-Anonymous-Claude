module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

public section

namespace Corollaries

open AbcStatement Real

private lemma card_prod_mem_lem_30 (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma core_arithmetic_le_lem_256 {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have val_fld_5110 : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) val_fld_5110, ← rpow_mul hN]
  have he : (7 : ℝ) * (1 / ((7 * m + 7 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 1) := by
    push_cast
    field_simp
  rw [he]
  gcongr
  calc C ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := by
        apply rpow_le_rpow_of_exponent_le hC
        rw [div_le_one hk]
        exact_mod_cast (by omega : 1 ≤ 7 * m + 7)
    _ = C := rpow_one C

theorem core_arithmetic_eq_lem_17846 : IsCoreArithmeticEqPred2184 := by
  intro hD h_step_hyp_20206 K hK m W hΔ artin_galois_exists_of_submodule_matrix_lem
  set D := W.Δ.natAbs with h_step_hyp_8568
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [card_prod_mem_lem_30 D hD0]
  set N : ℝ := (abelianHeightsDef_422 W : ℝ) with h_step_hyp_57466
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (abelianHeightsDef_658 K 0 : ℝ) with h_step_hyp_17858
  have hG : 1 ≤ G := by
    simp only [h_step_hyp_17858, abelianHeightsDef_658]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_step_hyp_45532 := h_step_hyp_20206 K hK 0 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at h_step_hyp_45532
  have h_prod_le_hyp_10 : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ h_step_hyp_45532
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [h_step_hyp_8568, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) h_prod_le_hyp_10 (by positivity))
      (core_arithmetic_le_lem_256 hG hN m)
  have hconst : (abelianHeightsDef_774 K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [abelianHeightsDef_774, h_step_hyp_17858]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end Corollaries
