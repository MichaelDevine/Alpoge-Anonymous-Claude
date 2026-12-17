module

public import Proofs.Measure.MeasureMatrixZmod35
public import Proofs.Measure.MeasureZmodPrimeNonempty5

@[expose] public section

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem zmod_ne_zero_of_prime_lem_9 (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end aux_sym_4249.aux_sym_1256
