import Proofs.Valuation.ValuationDerivationPolyEq19

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem aux_le_lem_6564 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem aux_lt_lem_153 {y : F} (h2 : v 2 < 1) (hy : v y ≤ 1) (h_step_21241 : v (y ^ 8 - 1) < 1) : v (y - 1) < 1 := by
  have hQ : v (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y - (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) ≤ 1 := by
    have hp : ∀ (n k : ℕ), v ((n : F) * y ^ k) ≤ 1 := fun n k => by
      rw [map_mul, map_pow]; exact mul_le_one' (aux_le_lem_6564 v n) (pow_le_one₀ zero_le' hy)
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
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt h_step_21241 ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ) h2
  have := aux_lt_lem_271 v (M := 1) (by simpa using h)
  exact this

theorem aux_lt_lem_1136 {a : Fin 4 → F} (h2 : v 2 < 1) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_3246 : ∀ i, v (a i) = aux_sym_4 v a)
    (hbe : v (a 0 ^ 8 - a 1 ^ 8) < aux_sym_4 v a ^ 8) :
    v (a 2 / a 3 - 1) < 1 ∧ v (a 0 / a 3 - a 1 / a 3) < 1 := by
  have h3 : v (a 3) ≠ 0 := (Valuation.ne_zero_iff v).2 (aux_sym_8036 3)
  have h1 : v (a 1) ≠ 0 := (Valuation.ne_zero_iff v).2 (aux_sym_8036 1)
  have hn : aux_sym_4 v a ≠ 0 := aux_sym_3246 3 ▸ h3
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  constructor
  · apply aux_lt_lem_153 v h2
    · rw [map_div₀, aux_sym_3246 2, aux_sym_3246 3, div_self hn]
    · have : (a 2 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 3 ^ 8 := by
        rw [← e2]; field_simp [aux_sym_8036 3]
      rw [this, map_div₀, map_pow, aux_sym_3246 3]
      exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
  · have hr : v (a 0 / a 1 - 1) < 1 := by
      apply aux_lt_lem_153 v h2
      · rw [map_div₀, aux_sym_3246 0, aux_sym_3246 1, div_self hn]
      · have : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp [aux_sym_8036 1]
        rw [this, map_div₀, map_pow, aux_sym_3246 1]
        exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
    have : a 0 / a 3 - a 1 / a 3 = (a 0 / a 1 - 1) * (a 1 / a 3) := by field_simp [aux_sym_8036 1, aux_sym_8036 3]
    rw [this, map_mul, map_div₀ v (a 1), aux_sym_3246 1, aux_sym_3246 3, div_self hn, mul_one]
    exact hr

end
end aux_sym_5167.AuxNs1900
