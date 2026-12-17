module

public import Proofs.Metric.DistLogSqrt
import Proofs.General.LogEnnrealNnreal2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315
open aux_sym_4249.AuxNs1028.AuxStruct10 (aux_decl_429)

namespace PrimeLogNs4

theorem log_sum_eq_lem_42 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem log_sum_le_lem_75 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem aux_le_lem_1718 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end PrimeLogNs4

open PrimeLogNs4 in
theorem aux_decl_150 : aux_sym_10280 := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logSumDef_29
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [log_sum_eq_lem_42]
    unfold logSumDef_29
    exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_9732 ℓ (aux_le_lem_1718 hφ ℓ) U U'

open PrimeLogNs4 in
theorem e2 : AuxNs119 := by
  intro A m φ U U' h_step_3945 hφ
  simp only [logSumDef_29, ← Finset.sum_add_distrib, ← mul_add]
  exact log_sum_le_lem_75 fun ℓ => AuxNs6456.aux_le_lem_3222 ℓ (aux_le_lem_1718 hφ ℓ) U U' h_step_3945

end aux_sym_5167.E.AuxNs1675
