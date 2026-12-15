import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSum28
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2860
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

theorem log_sum_mem_lem_40 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem log_sum_le_of_prime_lem_32 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem core_arithmetic_le_of_prime_lem_62 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem log_eq_lem_142 : IsLogLePred46 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_sum_mem_lem_40]
  exact log_sum_le_of_prime_lem_32 fun ℓ =>
    CoreArithmeticNs3746.core_arithmetic_le_lem_6172 ℓ (core_arithmetic_le_of_prime_lem_62 hφ ℓ) U U'

theorem core_arithmetic_eq_lem_5800 : IsCoreArithmeticLePred150 := by
  intro A m φ U U' h_step_hyp_4496 hφ
  simp only [logSumDef_28, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_prime_lem_32 fun ℓ =>
    CoreArithmeticNs3746.core_arithmetic_le_lem_2130 ℓ (core_arithmetic_le_of_prime_lem_62 hφ ℓ) U U' h_step_hyp_4496

end ExplicitBounds.CoreArithmeticNs2860
