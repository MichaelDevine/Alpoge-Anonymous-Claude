module
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028ProdEq388Part2

@[expose] public section

namespace CombinatoricsGraphNs1028
open Finset TensorSpectrum
open Classical
noncomputable section

def bitonicCompareSwap {α : Type} [LinearOrder α] {u : ℕ} (l : BitHypercube u × Fin u) (it : BitHypercube u → α) (p : BitHypercube u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def bitonicNetworkValid {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BitHypercube u × Fin u) → (BitHypercube u → α) → Prop
  | [], _ => True
  | l :: artin_galois_le_lem_820, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      bitonicNetworkValid key artin_galois_le_lem_820 (bitonicCompareSwap l it)
def BitonicSortingUniqueness : Prop := ∀ u, ∃ ly : List (BitHypercube u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BitHypercube u → α, bitonicNetworkValid key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end CombinatoricsGraphNs1028
