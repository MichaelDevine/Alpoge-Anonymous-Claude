module
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

namespace AuxNs3019

def finsetProdDef_22 (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def auxDef_2036 (n d k : ℕ) : ℕ := n + (k - 1) * d

def coprimeDef_18 (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ finsetProdDef_22 n d k = y ^ l

def prodDef_78 (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end AuxNs3019
