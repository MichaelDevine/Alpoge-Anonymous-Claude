module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial AbcStatement

private theorem log_coeff_nat_deg_le_lem_2 {F : Type} [Field F] [NumberField F] (b : ℝ) (x : F) :
    ∀ (m : ℕ) (P : F[X]), P.natDegree ≤ m → (∀ k, ht (P.coeff k) ≤ b) →
      ht (P.eval x) ≤ m * (ht x + Real.log 2) + (m + 1) * b := by
  intro m
  induction m with
  | zero =>
    intro P hP hb
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    simpa using hb 0
  | succ m ih =>
    intro P hP hb
    have hQ : P.divX.natDegree ≤ m := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have h₁ := ih P.divX hQ fun k => by simpa [coeff_divX] using hb (k + 1)
    have h₂ := log_le_lem_156 (P.divX.eval x * x) (P.coeff 0)
    have h₃ := log_height_le_lem_132 (P.divX.eval x) x
    rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linarith [hb 0]

theorem core_arithmetic_eq_lem_16586 : CoeffNatDegStruct2 := by
  intro F _ _ P n b x hP hb
  have hx := log_height_le_lem_88 x
  have hb₀ : 0 ≤ b := (log_height_le_lem_88 _).trans (hb 0)
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := log_coeff_nat_deg_le_lem_2 b x n P hP hb
  nlinarith

end Corollaries.AbelianHeightsNs156
