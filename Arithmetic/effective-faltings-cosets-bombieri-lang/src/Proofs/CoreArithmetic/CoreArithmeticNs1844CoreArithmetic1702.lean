module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1038

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

noncomputable def coreArithmeticDef_1702 (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def coreArithmeticDef_246 (n : ℕ) : ℕ := coreArithmeticDef_1702 (n + 1) - coreArithmeticDef_1702 n

noncomputable def sumDef_616 (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (coreArithmeticDef_246 n : ℝ) ^ A) / N

def IsProdLePred20 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def primeProdDef_10 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def coreArithmeticDef_1434 (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end Arithmetic2.CoreArithmeticNs1844
