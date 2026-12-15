module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

namespace Corollaries

def prodDef_106 (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def coreArithmeticDef_436 (n d k : ℕ) : ℕ := n + (k - 1) * d

def IsCoprimeLePred12 (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ prodDef_106 n d k = y ^ l

def IsProdLtPred10 (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end Corollaries
