module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_4157

private theorem poly_log_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (b : ℝ) (x : F) :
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
    have h₂ := aux_le_lem_992 (P.divX.eval x * x) (P.coeff 0)
    have h₃ := aux_sym_8418 (P.divX.eval x) x
    rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linarith [hb 0]

theorem aux_lem_21483 : numberFieldPolyCoeffDef_2 := by
  intro F _ _ P n b x hP hb
  have hx := aux_sym_6339 x
  have hb₀ : 0 ≤ b := (aux_sym_6339 _).trans (hb 0)
  have aux_sym_5417 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := poly_log_le_of_number_field_lem b x n P hP hb
  nlinarith

end AuxNs3019.AuxNs1893
