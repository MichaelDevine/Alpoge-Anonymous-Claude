module
public import Proofs.CoreArithmetic.ExplicitInequalitiesPrimeInjProd
public import Proofs.CoreArithmetic.ExplicitInequalitiesCombinatoricsGraphNs1026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open Filter Topology

def IsCoreArithmeticLePred406 : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ IsAbsLePred136 m ∧ IsAbsLePred136 m ≤ m

def IsCoreArithmeticEqPred2606 : Prop := IsCoreArithmeticLePred506 → IsCoreArithmeticLePred406

def IsNcardAbsSumLePred : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    sumDef_616 A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < IsAbsLePred136 m, (IsAbsLePred136 m : ℝ) ^ A) / N

def CoreArithmeticNs1390 : Prop := CoreArithmeticNs3370 → IsCoreArithmeticLePred406 → IsNcardAbsSumLePred

def IsSumLePred76 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < IsAbsLePred136 m, (IsAbsLePred136 m : ℝ) ^ A ≤
      (coreArithmeticDef_1364 c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (coreArithmeticDef_566 (a + 2) : ℝ)) * N / G

def CombinatoricsGraphNs992 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, IsNcardAbsLePred26 c → CoreArithmeticNs3524 → IsCoreArithmeticLePred406 → CoreArithmeticNs1774 →
    IsSumLePred76 c

def IsAbsLePred126 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, sumDef_286 c a j ≤ N →
    sumDef_286 c a j ≤ N' → |sumDef_616 A N - sumDef_616 A N'| ≤ 1 / ((j : ℝ) + 1)

def CoreArithmeticNs3766 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, IsNcardAbsSumLePred → IsSumLePred76 c → IsNcardAbsLePred22 → IsAbsLePred126 c

def IsTendstoAbsExistsPred2 : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def IsComputableEqPred6 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (sumDef_286 c)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
