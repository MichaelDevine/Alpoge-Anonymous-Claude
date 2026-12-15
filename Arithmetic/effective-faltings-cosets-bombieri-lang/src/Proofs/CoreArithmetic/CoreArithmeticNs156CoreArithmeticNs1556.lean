module
public import Proofs.WittSubspace.CoreArithmeticNs156Matrix690Part2

@[expose] public section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

def CoreArithmeticNs1556 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ wittSubspaceDef_62 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((wittSubspaceDef_62 q + 1) * 2) ≤ 2 ^ wittSubspaceDef_584 q

def CoreArithmeticNs3688 : Prop := ∀ q : ℕ, Computable (wittSubspaceDef_748 q) ∧ Computable (mvpolyPolyDef_960 q)

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
