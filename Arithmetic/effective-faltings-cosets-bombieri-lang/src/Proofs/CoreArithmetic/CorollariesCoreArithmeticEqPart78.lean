module
public import Proofs.AbelianHeights.CorollariesSzpiroIndex

@[expose] public section

namespace Corollaries

def IsCoreArithmeticEqPred474 : Prop :=
  ∀ C : ℕ → ℕ, IsAbsNePred22 C → IsAbsNePred4 (1 / 50) (C 1)

end Corollaries
