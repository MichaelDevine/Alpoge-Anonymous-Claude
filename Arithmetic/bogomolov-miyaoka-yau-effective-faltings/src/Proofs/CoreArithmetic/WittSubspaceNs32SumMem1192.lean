module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

theorem sum_mem_lem_1192 : IsPrimeEqPred126 := by
  intro p hp R _ a b
  have hsum : ∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m) =
      ∑ m ∈ Finset.Ioo 0 p, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : R) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [sumDef_32, hsum, add_pow_prime_eq' hp]
  ring

end Arithmetic2.CurveReduction.WittSubspaceNs32
