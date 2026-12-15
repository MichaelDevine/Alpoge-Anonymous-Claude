module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred204Part3
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2

@[expose] public section

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem zmod_ne_zero_of_prime_lem_22 (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end PlacedTensorLiouville.MatrixLinearNs370
