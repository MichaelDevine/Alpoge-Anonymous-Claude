module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

theorem core_arithmetic_eq_lem_12906 (hQ : IsCoreArithmeticLePred70) (hD : CoreArithmeticNs126) (hC : IsConvexMeasureExistsPred) (hS : CoreArithmeticNs1814)
    (hT : IsCoreArithmeticLePred322) (hU : IsCoreArithmeticLePred432) (C : ℝ → ℝ) (hP : IsNcardAbsNeZeroPred C) :
    IsCoreArithmeticLePred404 (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  intro ε hε n a hn
  set m := normSumDef_2 4 n a ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hS' := hS C hP ε hε n a hn
  have hT' := hT C hP ε hε n a hn
  have hU' := hU C hP ε hε n a hn
  have hD' := hD 4 n a
  have hmono := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))))) a).1 (by
        intro x₁ x₂ x₃ x₄ h
        rcases hC 4 x₁ x₂ x₃ x₄ h with h' | h' | h' | h' <;> tauto)
  have e1 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)))) a).2.1
  have e2 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))) a).2.1
  have matrix_linear_eq_lem_9940 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ IsCoreArithmeticNeZeroPred10 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a).2.1
  have h3 : 3 * m ≤ 3 * ((n : ℝ) ^ ε * m) := by nlinarith
  unfold derivIntegralDef
  nlinarith [hmono, e1, e2, matrix_linear_eq_lem_9940, hS', hT', hU', hD', h3]

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
