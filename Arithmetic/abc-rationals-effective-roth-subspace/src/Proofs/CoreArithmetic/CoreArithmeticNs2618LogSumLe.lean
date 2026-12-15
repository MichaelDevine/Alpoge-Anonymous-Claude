import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSumMem

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

private theorem log_sum_le_of_prime_lem_38 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' ≤ logPrimeDef_6 A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' ≤ CoreArithmeticNs2860.logPrimeAbsDef_2 A U U' :=
    (CoreArithmeticNs3746.log_prime_eq_lem_2 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold logPrimeDef_6
  linarith

private theorem log_sum_le_of_prime_lem_10 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ coreArithmeticDef_100 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem log_sum_le_lem_138 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    Real.log m * φ * ConvexMeasureNs2062.rel U U' - CoreArithmeticNs2860.logSumDef_28 A m φ U U' ≤
      ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
  rw [sub_le_iff_le_add', CoreArithmeticNs2860.log_sum_mem_lem_40]
  simp only [CoreArithmeticNs2860.logSumDef_28, ← Finset.sum_add_distrib, ← mul_add]
  exact CoreArithmeticNs2860.log_sum_le_of_prime_lem_32 fun ℓ =>
    CoreArithmeticNs3746.core_arithmetic_le_lem_3806 ℓ d (CoreArithmeticNs2860.core_arithmetic_le_of_prime_lem_62 hφ ℓ) hU hU'

theorem core_arithmetic_eq_lem_2460 : IsPrimeLePred122 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using log_sum_le_of_prime_lem_38 d q hS hT (Finset.notMem_empty q), ?_⟩
  have IsPolyCoeffNatDegLePred6 := d.matrix_card_le_lem_2 hS hT
  have hb := mul_le_mul_of_nonneg_left (MatrixLinearNs110.convex_measure_le_lem_3290 q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at IsPolyCoeffNatDegLePred6
  unfold logPrimeDef_4 logPrimeDef_6 CoreArithmeticNs2860.logPrimeAbsDef_2
  linarith

theorem core_arithmetic_eq_lem_19266 : IsPrimeLePred30 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact CoreArithmeticNs2860.log_sum_le_of_prime_lem_32 fun ℓ =>
      have h_step_hyp_54152 := CoreArithmeticNs2860.core_arithmetic_le_of_prime_lem_62 hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (CoreArithmeticNs3746.core_arithmetic_ne_lem_128 (A.prop_fld_224 ℓ U).1.2.1 (h_step_hyp_54152.trans hle') _)
        ((A.pl ℓ).T.convex_measure_le_lem_3936 _ (CoreArithmeticNs3168.core_arithmetic_le_lem_3730 hle' _))
  · have hs := log_sum_le_of_prime_lem_38 d q hU hU' (log_sum_le_of_prime_lem_10 hq)
    have h_step_hyp_54152 := CoreArithmeticNs2860.core_arithmetic_le_of_prime_lem_62 (m := m) hφ
    have hsup : CoreArithmeticNs2860.logSumDef_28 A m φ (U ⊔ U') V ≤ CoreArithmeticNs2860.logSumDef_28 A m φ U V +
        CoreArithmeticNs2860.logSumDef_28 A m φ U' V +
        ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
      simp only [CoreArithmeticNs2860.logSumDef_28, ← Finset.sum_add_distrib, ← mul_add]
      exact CoreArithmeticNs2860.log_sum_le_of_prime_lem_32
          fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_868 ℓ d (h_step_hyp_54152 ℓ) hU hU' V
    have hinf : CoreArithmeticNs2860.logSumDef_28 A m φ V (U ⊓ U') ≤ CoreArithmeticNs2860.logSumDef_28 A m φ V U +
        CoreArithmeticNs2860.logSumDef_28 A m φ V U' +
        ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
      simp only [CoreArithmeticNs2860.logSumDef_28, ← Finset.sum_add_distrib, ← mul_add]
      exact CoreArithmeticNs2860.log_sum_le_of_prime_lem_32
          fun ℓ => CoreArithmeticNs3746.core_arithmetic_le_lem_156 ℓ d (h_step_hyp_54152 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have lin_indep_submodule_disjoint_exists_lem : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => coreArithmeticDef_100 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ h_le_hyp_8414 =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 h_le_hyp_8414)
    have hq' : q ∉ Finset.univ.biUnion fun f => coreArithmeticDef_100 (m f) := by
      simpa using fun f => log_sum_le_of_prime_lem_10 (hq f)
    refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_138 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion lin_indep_submodule_disjoint_exists_lem]
    exact log_sum_le_of_prime_lem_38 d q hU hU' hq'

end ExplicitBounds.CoreArithmeticNs2618
