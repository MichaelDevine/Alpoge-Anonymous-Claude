module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1364

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def CombinatoricsGraphNs1026 : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def IsCoreArithmeticIffPred58 : Prop :=
  ∀ z g m : ℕ, IsCoreArithmeticLePred280 z g (m + z.factorial ^ 2) ↔ IsCoreArithmeticLePred280 z g m

def IsSqrtNcardAbsLePred : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ IsCoreArithmeticLePred280 z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def CoreArithmeticNs734 : Prop := CoreArithmeticNs3524 → CoreArithmeticNs2036 → IsSqrtNcardAbsLePred

def IsNcardAbsLePred22 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, coreArithmeticDef_1486 g j ≤ N → coreArithmeticDef_1486 g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def CoreArithmeticNs1200 : Prop :=
  CombinatoricsGraphNs1026 → IsCoreArithmeticIffPred58 → IsSqrtNcardAbsLePred → IsNcardAbsLePred22

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
