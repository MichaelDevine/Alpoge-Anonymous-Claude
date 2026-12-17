module
public import Proofs.Polynomial.PolyPrimeCoprime

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

noncomputable def auxDef_8084 (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def auxDef_973 (n : ℕ) : ℕ := auxDef_8084 (n + 1) - auxDef_8084 n

noncomputable def finsetSumDef_153 (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (auxDef_973 n : ℝ) ^ A) / N

def prodDef_55 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def finsetProdDef_24 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def auxDef_6870 (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end aux_sym_5167.AuxNs3164
