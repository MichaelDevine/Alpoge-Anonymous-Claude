import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart10

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem abs_le_lem_1476 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem core_arithmetic_le_lem_818 {y : F} (h2 : v 2 < 1) (hy : v y ≤ 1) (h_dvd_hyp_98 : v (y ^ 8 - 1) < 1) : v (y - 1) < 1 := by
  have hQ : v (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y - (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) ≤ 1 := by
    have hp : ∀ (n k : ℕ), v ((n : F) * y ^ k) ≤ 1 := fun n k => by
      rw [map_mul, map_pow]; exact mul_le_one' (abs_le_lem_1476 v n) (pow_le_one₀ zero_le' hy)
    have e1 : (4 : F) * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y =
        ((4 : ℕ) : F) * y ^ 7 + ((28 : ℕ) : F) * y ^ 5 + ((28 : ℕ) : F) * y ^ 3 + ((4 : ℕ) : F) * y ^ 1 := by
      push_cast; ring
    have e2 : (14 : F) * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1 =
        ((14 : ℕ) : F) * y ^ 6 + ((35 : ℕ) : F) * y ^ 4 + ((14 : ℕ) : F) * y ^ 2 + ((1 : ℕ) : F) * y ^ 0 := by
      push_cast; ring
    rw [e1, e2]
    refine (v.map_sub _ _).trans (max_le ?_ ?_) <;>
      exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ((v.map_add _ _).trans
        (max_le (hp _ _) (hp _ _))) (hp _ _))) (hp _ _))
  have e : (y - 1) ^ 8 = (y ^ 8 - 1) - 2 * (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y -
      (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) := by ring
  have h : v ((y - 1) ^ 8) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt h_dvd_hyp_98 ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ) h2
  have := core_arithmetic_le_lem_1422 v (M := 1) (by simpa using h)
  exact this

theorem core_arithmetic_lt_lem_768 {a : Fin 4 → F} (h2 : v 2 < 1) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (core_arithmetic_eq_lem_7230 : ∀ i, v (a i) = norm_le_lem v a)
    (hbe : v (a 0 ^ 8 - a 1 ^ 8) < norm_le_lem v a ^ 8) :
    v (a 2 / a 3 - 1) < 1 ∧ v (a 0 / a 3 - a 1 / a 3) < 1 := by
  have h3 : v (a 3) ≠ 0 := (Valuation.ne_zero_iff v).2 (coeff_ne_zero_of_val_lem 3)
  have h1 : v (a 1) ≠ 0 := (Valuation.ne_zero_iff v).2 (coeff_ne_zero_of_val_lem 1)
  have hn : norm_le_lem v a ≠ 0 := core_arithmetic_eq_lem_7230 3 ▸ h3
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  constructor
  · apply core_arithmetic_le_lem_818 v h2
    · rw [map_div₀, core_arithmetic_eq_lem_7230 2, core_arithmetic_eq_lem_7230 3, div_self hn]
    · have : (a 2 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 3 ^ 8 := by
        rw [← e2]; field_simp [coeff_ne_zero_of_val_lem 3]
      rw [this, map_div₀, map_pow, core_arithmetic_eq_lem_7230 3]
      exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
  · have hr : v (a 0 / a 1 - 1) < 1 := by
      apply core_arithmetic_le_lem_818 v h2
      · rw [map_div₀, core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, div_self hn]
      · have : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp [coeff_ne_zero_of_val_lem 1]
        rw [this, map_div₀, map_pow, core_arithmetic_eq_lem_7230 1]
        exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
    have : a 0 / a 3 - a 1 / a 3 = (a 0 / a 1 - 1) * (a 1 / a 3) := by field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
    rw [this, map_mul, map_div₀ v (a 1), core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 3, div_self hn, mul_one]
    exact hr

end
end Arithmetic2.ArtinGaloisNs780
