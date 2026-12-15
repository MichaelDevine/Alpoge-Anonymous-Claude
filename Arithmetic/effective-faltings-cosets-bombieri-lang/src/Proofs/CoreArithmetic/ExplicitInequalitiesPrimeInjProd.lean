module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1364

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def IsPrimeInjProdExistsPred (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, coreArithmeticDef_1364 c k ≤ x → coreArithmeticDef_2780 k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def CombinatoricsGraphNs452 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, IsProdLePred26 c → CoreArithmeticNs1204 → CoreArithmeticNs3572 →
    CombinatoricsGraphNs886 → IsCardProdExistsPred4 → IsPrimeInjProdExistsPred c

def IsNcardAbsLePred28 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, coreArithmeticDef_1364 c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (coreArithmeticDef_566 k : ℝ) * x / (t : ℝ) ^ k

def CoreArithmeticNs838 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, IsPrimeInjProdExistsPred c → IsCoreArithmeticLePred506 → IsPrimeInjNcardLePred →
    CoreArithmeticNs1774 → IsNcardAbsLePred28 c

def IsNcardAbsLePred26 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | coreArithmeticDef_1364 c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (coreArithmeticDef_566 k : ℝ) * N / (t : ℝ) ^ k

def IsCoreArithmeticEqPred2776 : Prop := ∀ c : ℕ → ℕ → ℕ, IsNcardAbsLePred28 c → IsNcardAbsLePred26 c

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
