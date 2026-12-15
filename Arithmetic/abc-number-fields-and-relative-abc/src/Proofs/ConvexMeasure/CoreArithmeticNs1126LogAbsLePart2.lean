import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2
import Proofs.ConvexMeasure.CoreArithmeticNs134PrimeEqZeroPart2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs636

theorem log_abs_le_of_prime_lem_8 (ℓ val_fld_2370 : Nat.Primes) :
    |(if val_fld_2370 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log val_fld_2370 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end ConvexMeasureNs636

theorem convex_measure_eq_lem_7060 (merge : CoreArithmeticNs2800) (sup : CoreArithmeticNs2056.IsPrimeLePred92) : ConvexMeasureNs636 := by
  classical
  intro A y z δ R hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz ℓ n hn
  have hy' := (hy.convex_measure_lt_lem_136 (le_max_left R δ)).abs_lt_lem_430 hδ
  have hz' := (hz.convex_measure_lt_lem_136 (le_max_left R δ)).abs_lt_lem_430 hδ
  have h := merge A hδ (le_max_right R δ) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (hy.convex_measure_lt_lem_136 (le_max_left R δ))
    (hz.convex_measure_lt_lem_136 (le_max_left R δ)) (fun S => A.B.primePrimeDef_26 ℓ S n) (ConvexMeasureNs1954.prime_eq_zero_lem_42 A ℓ n)
    (fun val_fld_2370 => if val_fld_2370 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (ConvexMeasureNs636.log_abs_le_of_prime_lem_8 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := ConvexMeasureNs1954.witt_subspace_eq_zero_of_prime_lem A ℓ hn
  rw [ConvexMeasureNs1954.integral_eq_of_prime_lem_2 A ℓ polynomial_rings_eq_lem_7266.1 hn, ConvexMeasureNs1954.integral_eq_of_prime_lem_2 A ℓ abelianHeightsDef_16.1 hn,
    ConvexMeasureNs1954.integral_eq_of_prime_lem_2 A ℓ (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16).1 hn,
    hy'.sum_integral_mem_lem_10 hδ (fun S => A.B.primePrimeDef_26 ℓ S n) (ConvexMeasureNs1954.prime_eq_zero_lem_42 A ℓ n) top le_rfl,
    hz'.sum_integral_mem_lem_10 hδ (fun S => A.B.primePrimeDef_26 ℓ S n) (ConvexMeasureNs1954.prime_eq_zero_lem_42 A ℓ n) top le_rfl,
    (hy'.box hδ hz').sum_integral_mem_lem_10 hδ (fun S => A.B.primePrimeDef_26 ℓ S n) (ConvexMeasureNs1954.prime_eq_zero_lem_42 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
