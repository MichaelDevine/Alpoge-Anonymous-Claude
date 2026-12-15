import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm

namespace WittSubspaceNs214

theorem padic_val_log_sum_mem_lem_4 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padic_val_log_ne_zero_lem (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_le_lem_1218 {z : ℤ} (hz : z ≠ 0) : artinGaloisDef z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [artinGaloisDef, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end WittSubspaceNs214

open WittSubspaceNs214 in
theorem primeSpectrumIdealNormIdealDef_10 : WittSubspaceNs214 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have diff_on_diff_exists_lem_8 : logNorm a = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm, log_le_lem_1218 hz, padic_val_log_sum_mem_lem_4, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padic_val_log_ne_zero_lem, mul_div_assoc]
  refine ⟨diff_on_diff_exists_lem_8, ?_⟩
  rw [padicValFinrankLogDef, diff_on_diff_exists_lem_8]
  by_cases hq : q ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have core_arithmetic_eq_lem_15176 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padic_val_log_ne_zero_lem]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, core_arithmetic_eq_lem_15176]
    simp

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
