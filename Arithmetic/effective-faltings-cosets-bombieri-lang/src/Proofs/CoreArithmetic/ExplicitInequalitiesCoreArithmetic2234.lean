module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

def coreArithmeticDef_2234 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def IsCoreArithmeticLePred28 (B : ℕ) : Prop :=
  ∀ n m : ℕ, IsPrimeEqZeroPred22 n → IsArtinGaloisExistsPred114 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def CoreArithmeticNs434 : Prop :=
  ∀ K : ℕ, IsAbsNeZeroPred2 (1 / 10) K → IsCoreArithmeticLePred28 ((K + 1) ^ 14)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
