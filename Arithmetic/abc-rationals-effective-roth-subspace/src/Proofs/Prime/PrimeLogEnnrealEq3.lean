import Proofs.Metric.DistLogSqrt2
import Proofs.Measure.MeasureMatrixTendstoDefs2

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs4896
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

theorem log_sum_eq_lem_38 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem log_sum_le_of_finset_lem_28 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem aux_le_lem_7545 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem aux_lem_19619 : logDef_81 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_sum_eq_lem_38]
  exact log_sum_le_of_finset_lem_28 fun ℓ =>
    AuxNs6456.aux_le_lem_9732 ℓ (aux_le_lem_7545 hφ ℓ) U U'

theorem aux_lem_7486 : auxDef_4457 := by
  intro A m φ U U' h_step_3945 hφ
  simp only [aux_sym_10995, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_of_finset_lem_28 fun ℓ =>
    AuxNs6456.aux_le_lem_3222 ℓ (aux_le_lem_7545 hφ ℓ) U U' h_step_3945

end aux_sym_4781.AuxNs4896
