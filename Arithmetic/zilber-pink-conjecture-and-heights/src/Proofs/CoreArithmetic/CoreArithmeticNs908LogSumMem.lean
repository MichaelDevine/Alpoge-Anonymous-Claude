module

public import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExists
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

namespace CoreArithmeticNs1986

theorem log_sum_mem_lem_46 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem log_sum_le_of_prime_lem_58 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem convex_measure_le_of_prime_lem_2 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end CoreArithmeticNs1986

open CoreArithmeticNs1986 in
theorem abelian_heights_eq_lem_14 : CoreArithmeticNs3744 := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logSumDef_22
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [log_sum_mem_lem_46]
    unfold logSumDef_22
    exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_6172 ℓ (convex_measure_le_of_prime_lem_2 hφ ℓ) U U'

open CoreArithmeticNs1986 in
theorem e2 : EuclideanPlaneR2 := by
  intro A m φ U U' h_step_hyp_4496 hφ
  simp only [logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_58 fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_2130 ℓ (convex_measure_le_of_prime_lem_2 hφ ℓ) U U' h_step_hyp_4496

end Arithmetic2.E.CoreArithmeticNs908
