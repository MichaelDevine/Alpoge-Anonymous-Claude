module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

public section

namespace AuxNs3019

private lemma aux_le_lem_6136 (A B : ℤ) :
    |(aux_sym_2112 A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(aux_sym_2112 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold aux_sym_2112
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(aux_sym_2112 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma log_le_lem_852 (A B : ℤ) (hD : aux_sym_2112 A B ≠ 0) :
    Real.log |(aux_sym_2112 A B : ℝ)| ≤ 6 * logDef_64 A B := by
  have hpos : 0 < |(aux_sym_2112 A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(aux_sym_2112 A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (aux_le_lem_6136 A B)
    _ = 6 * logDef_64 A B := by
        rw [Real.log_pow, logDef_64]
        norm_num

theorem aux_lem_17514 : auxDef_5262 := by
  rintro ⟨c, hc, h⟩
  refine ⟨c / 6, by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(aux_sym_2112 A B : ℝ)| ≤ c / 6 * (6 * logDef_64 A B) :=
        mul_le_mul_of_nonneg_left (log_le_lem_852 A B hD) (by positivity)
    _ = c * logDef_64 A B := by ring
    _ ≤ filterDef_7 P := h A B hD hR P hP

end AuxNs3019

end
