module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic896

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

open scoped Nat

def CoreArithmeticNs3072 : Prop :=
  IsCoreArithmeticLePred68 → IsLogLePred40 → ∀ K₀ : ℕ, IsAbsNeZeroPred32 1 K₀ →
    IsLogNeZeroPred2 (coreArithmeticDef_896 K₀)

def CoreArithmeticNs860 : Prop :=
  IsCoreArithmeticLePred68 → ∀ K₀ : ℕ, IsAbsNeZeroPred72 1 K₀ →
    IsCoreArithmeticNeZeroPred2 (coreArithmeticDef_2020 K₀)

def IsCardAbsSumLePred : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def CoreArithmeticNs1956 : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def CoreArithmeticNs338 : Prop :=
  IsPolynomialRingsNeZeroPred28 → IsCardAbsSumLePred → CoreArithmeticNs1956 → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → IsAbsNeZeroPred12 (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      IsCardProdLePred K

def CombinatoricsGraphNs224 : Prop :=
  ∀ K : ℕ → ℕ, IsCardProdLePred K → IsCardProdExistsPred8 (sumDef_372 K)

def CoreArithmeticNs2924 : Prop :=
  Primrec₂ coreArithmeticDef_896 ∧
    Primrec (fun p : ℕ × ℕ × ℕ => coreArithmeticDef_2020 p.1 p.2.1 p.2.2)

def CoreArithmeticNs582 : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => coreArithmeticDef_1722 p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (sumDef_372 K)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
