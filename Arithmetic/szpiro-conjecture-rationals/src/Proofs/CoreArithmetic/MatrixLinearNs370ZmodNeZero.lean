module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred204
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCore

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem zmod_ne_zero_of_prime_lem_22 (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end PlacedTensorLiouville.MatrixLinearNs370
