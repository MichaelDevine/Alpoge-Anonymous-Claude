import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLe382
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart20
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
open PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open PlacedTensorLiouville.ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_5370 {C : ℝ} (hC : (3 + 4 *
    √IsAbsIntegralLePred) * Real.pi ≤ C) :
    d.IsTensorLiouvilleLePred4 C := by
  intro x δ θ hδ a hx
  have fin : A.ConvexMeasureReductionNs2 (((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) := by
    refine ⟨FilteredRingGrading.convex_measure_finite_lem_16 _ θ hδ a, fun b => ?_⟩
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    exacts [convex_measure_eq_lem_3958, convex_measure_eq_lem_6330 ⟨x, _, hx, rfl⟩, convex_measure_eq_lem_6724]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.abs_iff_lem hδ
  have bound : ∀ b, -d.deg ((((A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a).step b) ≤
      (3 + 4 * √IsAbsIntegralLePred) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · rw [d.matrix_log_prime_eq_zero_lem, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toConvexMeasureNs210.convex_measure_eq_lem_6322 hx]
      refine convex_measure_le_of_abs_lem_32 x.abs_iff_lem hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.matrix_linear_eq_zero_lem_1686, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_le_lem_16 fin).neg
      ((integral_lt_of_integrable_lem hs).const_mul _) bound
  rw [integral_const_mul, convex_measure_eq_of_integral_lem hs] at le
  rw [D, ← integral_neg, (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).2]
  exact le.trans (by nlinarith)
theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_4186 {C : ℝ} (hC : 96 ≤
    C) : d.IsLogLePred24 C := by
  intro y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have h := d.log_sum_le_of_prime_lem_36 hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.matrix_card_le_lem_2 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [logPrimeSumDef_4, D]
  linarith

end ConvexMeasureNs62
namespace ConvexMeasureNs62
open PlacedTensorLiouville.ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

private theorem log_le_lem_1186 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.log_prime_sum_le_lem_26 {C : ℝ} (hC : 90 ≤
    C) : d.ConvexMeasureNs630 C := by
  intro k E ν e he
  linarith [CoreArithmeticFieldNs48.log_sum_le_lem_156 E d ν he, log_le_lem_1186 hC E.H e]

private theorem log_sum_le_of_prime_lem_18 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : WittSubspaceNs624 A k) (hR : 1 ≤ E.PolynomialRingsNs1248) {e : ℕ}
    (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
  have law := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (witt_subspace_le_lem_1076 E.toData2 E.fin e), log_le_lem_1186 hC E.H E.PolynomialRingsNs1248]

theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_5204 {C : ℝ} (hC : 90 ≤
    C) : d.IsLogPrimeSumExistsPred4 C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e),
      fun _ => ENNReal.toReal_nonneg,
    (log_sum_le_of_prime_lem_18 d) hC E hR he, fun P E' h => CoreArithmeticFieldNs48.core_arithmetic_le_of_prime_lem_78 E d h e⟩
  have law := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [log_le_lem_1186 hC E.H E.PolynomialRingsNs1248]

theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_6562 {C : ℝ} (hC : 90 ≤ C) :
    d.IsLogPrimeSumExistsPred6 C := by
  intro k E
  refine ⟨CoreArithmeticFieldNs48.IsSumPrimeExistsPred2 E, CoreArithmeticFieldNs48.prime_sum_le_lem_24 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => CoreArithmeticFieldNs48.convex_measure_eq_lem_6788 E h hp hp',
        fun p hp => CoreArithmeticFieldNs48.convex_measure_le_lem_1270 E h hp⟩⟩
  have artin_galois_eq_lem_548 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (CoreArithmeticFieldNs48.sum_le_of_prime_lem_10 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at artin_galois_eq_lem_548
  rw [Finset.sum_comm] at artin_galois_eq_lem_548
  refine artin_galois_eq_lem_548.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (log_sum_le_of_prime_lem_18 d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end ConvexMeasureNs62
end ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
