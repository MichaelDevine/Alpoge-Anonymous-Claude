module

public import Proofs.Measure.MeasureMatrixZmod5
public import Proofs.Measure.MeasureZmodPrimeNonempty

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem zmod_ne_zero_of_prime_lem_9 (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end aux_sym_4249.aux_sym_1256
