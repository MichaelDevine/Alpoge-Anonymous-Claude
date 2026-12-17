module
public import Proofs.NumberField.NumberFieldComputableCard

public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma card_prod_eq_lem_4 (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma aux_le_lem_313 {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have aux_sym_8366 : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) aux_sym_8366, ← rpow_mul hN]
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

theorem aux_lem_23160 : auxDef_10316 := by
  intro hD h_step_17875 K hK m W hΔ aux_sym_2099
  set D := W.Δ.natAbs with h_step_7547
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [card_prod_eq_lem_4 D hD0]
  set N : ℝ := (aux_sym_5228 W : ℝ) with h_step_50861
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (auxDef_10742 K 0 : ℝ) with h_step_15761
  have hG : 1 ≤ G := by
    simp only [h_step_15761, auxDef_10742]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_2 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_step_40194 := h_step_17875 K hK 0 W hΔ aux_sym_2099
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at h_step_40194
  have h_step_19628 : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ h_step_40194
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [h_step_7547, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have aux_sym_5102 : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) h_step_19628 (by positivity))
      (aux_le_lem_313 hG hN m)
  have hconst : (auxDef_12858 K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [auxDef_12858, h_step_15761]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end AuxNs3019
