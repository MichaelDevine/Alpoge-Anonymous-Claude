module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.CoreArithmeticNs1844NcardAbsExists

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

def coreArithmeticDef_2574 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def coreArithmeticDef_2738 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def IsNcardAbsLePred24 (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def IsCoreArithmeticLePred126 (B : ℕ) : Prop := ∀ n : ℕ, IsArtinGaloisExistsPred114 3 n → IsArtinGaloisExistsPred114 3 (n + 2) → n ≤ B

def CoreArithmeticNs3416 : Prop :=
  CoreArithmeticNs3126 → IsNcardAbsExistsPred6 → CoreArithmeticNs3188 →
    ∀ j K x : ℕ, NaturalInequalityAt (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPrimeEqZeroPred22 n ∧ IsPrimeEqZeroPred22 (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def CoreArithmeticNs352 : Prop :=
  ∀ K : ℕ, IsAbsNeZeroPred2 (1 / 10) K → IsCoreArithmeticLePred126 ((5 * K) ^ 4)

def CoreArithmeticNs1086 : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (coreArithmeticDef_2574 K)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
