module
public import Proofs.General.AuxLemmas1113

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

namespace AuxNs814

private lemma aux_lem_20646 (k : ℕ) : auxDef_3499 k 1 :=
  ⟨Nat.one_pos, fun _ hl hdvd => absurd hdvd hl.not_dvd_one⟩

private lemma aux_lem_9443 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (3 : ℕ) + 1 / (2 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma aux_eq_lem_7396 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (2 : ℕ) + 1 / (3 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma aux_le_lem_7209 {K n : ℕ} (h : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K) : n ≤ (K + 1) ^ 14 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h1 : (n : ℝ) ≤ ((K : ℝ) + 1) ^ (14 : ℕ) := by
    calc (n : ℝ) = ((n : ℝ) ^ (217 / 3000 : ℝ)) ^ ((217 / 3000 : ℝ)⁻¹) :=
          (Real.rpow_rpow_inv h0 (by norm_num)).symm
      _ ≤ ((K : ℝ) + 1) ^ ((217 / 3000 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ ((K : ℝ) + 1) ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = ((K : ℝ) + 1) ^ (14 : ℕ) := by norm_cast
  exact_mod_cast h1

private lemma aux_le_lem_8732 {K : ℝ} (hK : auxDef_1049 (1 / 10) K) {n : ℕ}
    (hn : primeDef_187 n) (hm : auxDef_3499 3 (n + 1)) : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have h_step_55469 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((n + 1 : ℕ) : ℤ) (n : ℤ) 1 3 2 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_step_55469) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hm) (by rw [Int.natAbs_natCast]; exact hn)
    (by simpa using aux_lem_20646 100) (by push_cast; ring)
  have hM : (n : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((n + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((n : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_trans (le_max_left _ _) (le_max_right _ _))
    push_cast
    rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [aux_lem_9443, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

private lemma aux_le_lem_2900 {K : ℝ} (hK : auxDef_1049 (1 / 10) K) {m : ℕ}
    (hn : primeDef_187 (m + 1)) (hm : auxDef_3499 3 m) : ((m + 1 : ℕ) : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have h_step_55469 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((m + 1 : ℕ) : ℤ) (m : ℤ) 1 2 3 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_step_55469) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hn) (by rw [Int.natAbs_natCast]; exact hm)
    (by simpa using aux_lem_20646 100) (by push_cast; ring)
  have hM : ((m + 1 : ℕ) : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((m + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((m : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [aux_eq_lem_7396, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

end AuxNs814

open AuxNs814 in
theorem aux_lem_12680 : AuxNs814 := by
  intro K hK n m hn hm hnm
  rcases hnm with rfl | rfl
  · exact aux_le_lem_7209 (aux_le_lem_8732 hK hn hm)
  · exact aux_le_lem_7209 (aux_le_lem_2900 hK hn hm)

end aux_sym_5167.AuxNs3164.AuxNs3439
