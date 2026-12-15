import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2
import Proofs.CoreArithmetic.CoreArithmeticNs908LogSumMemPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

theorem core_arithmetic_le_of_prime_lem_22 {A : MatrixLinearNs110} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ U U' ≤ CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ' U U' :=
  ENNReal.toReal_mono (CoreArithmeticNs3746.core_arithmetic_ne_lem_128 (A.prop_fld_224 ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.convex_measure_le_lem_3936 _ (CoreArithmeticNs3168.core_arithmetic_le_lem_3730 h _))

theorem log_prime_sum_le_lem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ coreArithmeticDef_100 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem log_sum_le_of_prime_lem_54 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.ConvexMeasureNs104 U)
    (hU' : A.ConvexMeasureNs104 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' ≤ logPrimeDef_2 A q U U' := by
  have h : Real.log q * A.matrixPrimeDef_8 q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
    have h' := (CoreArithmeticNs3746.log_prime_eq_lem_2 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold logPrimeDef_2 CoreArithmeticNs908.logPrimeAbsDef
  linarith

theorem log_sum_le_lem_138 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.ConvexMeasureNs104 U) (hU' : A.ConvexMeasureNs104 U') :
    Real.log m * φ * rel U U' - CoreArithmeticNs908.logSumDef_22 A m φ U U' ≤ ∑ ℓ ∈ coreArithmeticDef_100 m,
        Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
  rw [sub_le_iff_le_add', CoreArithmeticNs908.CoreArithmeticNs1986.log_sum_mem_lem_46]
  simp only [CoreArithmeticNs908.logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
  exact CoreArithmeticNs908.CoreArithmeticNs1986.log_sum_le_of_prime_lem_58 fun ℓ =>
    CoreArithmeticNs3746.core_arithmetic_le_lem_3806 ℓ d (CoreArithmeticNs908.CoreArithmeticNs1986.convex_measure_le_of_prime_lem_2 hφ ℓ) hU hU'

theorem core_arithmetic_eq_lem_18832 : MatrixLinearNs2380 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold CoreArithmeticNs908.logSumDef_22
    exact CoreArithmeticNs908.CoreArithmeticNs1986.log_sum_le_of_prime_lem_58 fun ℓ => core_arithmetic_le_of_prime_lem_22 ℓ (CoreArithmeticNs908.CoreArithmeticNs1986.convex_measure_le_of_prime_lem_2 hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := log_sum_le_of_prime_lem_54 d q hU hU' (log_prime_sum_le_lem hq)
    have hsup : CoreArithmeticNs908.logSumDef_22 A m φ (U ⊔ U') V ≤
        CoreArithmeticNs908.logSumDef_22 A m φ U V + CoreArithmeticNs908.logSumDef_22 A m φ U' V + ∑ ℓ ∈ coreArithmeticDef_100 m,
            Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
      simp only [CoreArithmeticNs908.logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
      exact CoreArithmeticNs908.CoreArithmeticNs1986.log_sum_le_of_prime_lem_58 fun ℓ =>
        CoreArithmeticNs3746.core_arithmetic_le_lem_868 ℓ d (CoreArithmeticNs908.CoreArithmeticNs1986.convex_measure_le_of_prime_lem_2 hφ ℓ) hU hU' V
    have hinf : CoreArithmeticNs908.logSumDef_22 A m φ V (U ⊓ U') ≤
        CoreArithmeticNs908.logSumDef_22 A m φ V U + CoreArithmeticNs908.logSumDef_22 A m φ V U' + ∑ ℓ ∈ coreArithmeticDef_100 m,
            Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
      simp only [CoreArithmeticNs908.logSumDef_22, ← Finset.sum_add_distrib, ← mul_add]
      exact CoreArithmeticNs908.CoreArithmeticNs1986.log_sum_le_of_prime_lem_58 fun ℓ =>
        CoreArithmeticNs3746.core_arithmetic_le_lem_156 ℓ d (CoreArithmeticNs908.CoreArithmeticNs1986.convex_measure_le_of_prime_lem_2 hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have lin_indep_submodule_disjoint_exists_lem : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => coreArithmeticDef_100 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ h_le_hyp_8414 => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_le_hyp_8414)
    have hq' : q ∉ Finset.univ.biUnion fun f => coreArithmeticDef_100 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => log_prime_sum_le_lem (hq f)
    refine (Finset.sum_le_sum fun f _ => log_sum_le_lem_138 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion lin_indep_submodule_disjoint_exists_lem]
    exact log_sum_le_of_prime_lem_54 d q hU hU' hq'

end Arithmetic2.E.PolynomialRingsNs34
