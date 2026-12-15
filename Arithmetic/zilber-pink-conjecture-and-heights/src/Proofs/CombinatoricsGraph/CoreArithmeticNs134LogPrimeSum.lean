module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1150

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem log_prime_sum_le_lem_6 (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_le_lem_1150 2 H m

theorem log_sum_le_of_prime_lem_18 {k : ℕ} (E : WittSubspaceNs624 A k) (hR : 1 ≤ E.PolynomialRingsNs1248) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
  have h := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he s
  have h0 := d.nonpos _ (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem combinatorics_graph_eq_lem_4570 {C : ℝ} (hC : 90 ≤ C) : d.IsLogPrimeSumExistsPred4 C := by
  intro k E e he hR
  have hm := log_prime_sum_le_lem_6 E.H E.PolynomialRingsNs1248
  refine ⟨?_, fun P => A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => CoreArithmeticFieldNs48.core_arithmetic_le_of_prime_lem_78 E d h e⟩
  · have h := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := log_sum_le_of_prime_lem_18 d E hR he s
    nlinarith

theorem combinatorics_graph_eq_lem_3686 {C : ℝ} (hC : 90 ≤ C) : d.IsLogPrimeSumExistsPred6 C := by
  intro k E
  refine ⟨CoreArithmeticFieldNs48.IsSumPrimeExistsPred2 E, CoreArithmeticFieldNs48.prime_sum_le_lem_24 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => CoreArithmeticFieldNs48.convex_measure_eq_lem_6788 E h hp hp', fun p hp => CoreArithmeticFieldNs48.convex_measure_le_lem_1270 E h hp⟩⟩
  have hm := log_prime_sum_le_lem_6 E.H E.PolynomialRingsNs1248
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hR
  · have : ∀ P ∈ s, CoreArithmeticFieldNs48.IsSumPrimeExistsPred2 E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := CoreArithmeticFieldNs48.sum_le_of_prime_lem_10 E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.PolynomialRingsNs1248 := hR
    calc ∑ P ∈ s, CoreArithmeticFieldNs48.IsSumPrimeExistsPred2 E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
            A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E (j + 1)) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (CoreArithmeticFieldNs48.sum_le_of_prime_lem_10 E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ P ∈ s,
            A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E (j + 1)) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (∑ v, d.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.PolynomialRingsNs1248 + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact log_sum_le_of_prime_lem_18 d E hR1 hj' s
      _ = 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + 90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
