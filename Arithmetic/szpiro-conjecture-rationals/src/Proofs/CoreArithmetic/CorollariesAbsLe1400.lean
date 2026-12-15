module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

public section

namespace Corollaries

private lemma abs_le_lem_1400 (A B : ℤ) :
    |(wittSubspaceDef_222 A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(wittSubspaceDef_222 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold wittSubspaceDef_222
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(wittSubspaceDef_222 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma log_abs_le_lem_192 (A B : ℤ) (hD : wittSubspaceDef_222 A B ≠ 0) :
    Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ 6 * logAbsDef A B := by
  have hpos : 0 < |(wittSubspaceDef_222 A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(wittSubspaceDef_222 A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (abs_le_lem_1400 A B)
    _ = 6 * logAbsDef A B := by
        rw [Real.log_pow, logAbsDef]
        norm_num

theorem log_abs_le_lem_112 : IsWittSubspaceEqPred616 := by
  rintro ⟨c, hc, h⟩
  refine ⟨c / 6, by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ c / 6 * (6 * logAbsDef A B) :=
        mul_le_mul_of_nonneg_left (log_abs_le_lem_192 A B hD) (by positivity)
    _ = c * logAbsDef A B := by ring
    _ ≤ logHeightDef_4 P := h A B hD hR P hP

end Corollaries

end
