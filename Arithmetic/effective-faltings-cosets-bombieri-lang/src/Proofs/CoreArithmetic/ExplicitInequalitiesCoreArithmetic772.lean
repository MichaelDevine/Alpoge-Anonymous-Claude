module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.PolynomialRings.CorollariesSumNeZero

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

def coreArithmeticDef_772 (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def IsCoreArithmeticLePred76 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def IsCoprimeExistsPred30 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def CoreArithmeticNs1476 : Prop :=
  ∀ K : ℕ → ℕ, IsCoreArithmeticEqPred1018 K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def IsCoreArithmeticExistsPred128 : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def CoreArithmeticNs256 : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    IsSumNeZeroPred34 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def CoreArithmeticNs3274 : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def CoreArithmeticNs1494 : Prop :=
  ∀ κ C : ℕ, IsAbsSumProdEqZeroPred 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    IsSumNeZeroPred34 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def CoreArithmeticNs1724 : Prop :=
  IsCoprimeExistsPred30 → CoreArithmeticNs1476 → IsCoreArithmeticExistsPred128 → CoreArithmeticNs256 →
    CoreArithmeticNs3274 → CoreArithmeticNs1494 →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), IsCoreArithmeticEqPred1018 K → IsAbsSumProdEqZeroPred 4 κ C →
      IsCoreArithmeticLePred76 (coreArithmeticDef_772 (K 0) κ C)

def IsComputableEqPred116 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => coreArithmeticDef_772 p.1 p.2.1 p.2.2

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
