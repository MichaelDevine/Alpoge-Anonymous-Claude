module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {k : ℕ}
theorem witt_subspace_le_lem_1076 (E : ConvexMeasureNs2026.Data2 A.M k) (h : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)) (e : ℕ) : A.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  exact (E.matrix_linear_prop_lem_1748 (fun v => (h v).2) 0 e).2
theorem convex_measure_prop_lem_1248 (E : ConvexMeasureNs2026.Data2 A.M k) (h : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.ConvexMeasureReductionNs2 ((E.h A.mass).convex_measure_eq_lem_120 p) := by
  refine ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 (E.matrix_linear_eq_lem_9752.image fun b => b.convex_measure_eq_lem_120 p) ?_
    fun a => Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa only [E.matrix_linear_eq_lem_7538 _ hp] using matrix_eq_lem_2464 _ (E.matrix_linear_prop_lem_1748 (fun v => (h v).2) _ _).1
theorem witt_subspace_eq_lem_3204 (E : ConvexMeasureNs2026.Data2 A.M k) (h : ∀ v, A.ConvexMeasureReductionNs2 (E.z v)) (p : ℚ × ℚ) : A.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 p) := by
  by_cases hp : E.MatrixLinearNs2764 p
  · refine (convex_measure_prop_lem_1248 E h hp.1).core_arithmetic_le_of_cont_lem fun a => Or.inr (Or.inr ⟨a, ?_⟩)
    rw [E.matrix_linear_eq_lem_7882 hp]
    exact E.matrix_le_lem_62 _ hp
  · simpa [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_120, hp] using ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20
theorem WittSubspaceNs624.convex_measure_exists_of_prime_lem_4 (E : WittSubspaceNs624 A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0) :
    ∃ E', E.ArtinGaloisNs1788 P E' := by
  refine ⟨⟨(Int.castRingHom (PrimeZmodPrimeStruct P)).mapMatrix ∘ E.submoduleZmodDef_2, fun v => ?_, ?_, A.primeDef_126 P ∘ E.z,
    E.R, fun v => convex_measure_eq_lem_2164 P (E.int v)⟩,
    fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [Function.comp_apply, ← RingHom.map_det, E.one, map_one]
    exact one_ne_zero
  · intro v w hvw heq
    refine h hvw ((CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P _).1 ?_)
    simpa [sub_eq_zero] using heq
theorem core_arithmetic_le_of_prime_lem_86 (E : WittSubspaceNs624 A k) (P : Nat.Primes) (E' : ConvexMeasureNs2026.Data2 (A.res P).M k) (h : E.ArtinGaloisNs1788 P E')
    (e : ℕ) :
    A.red P (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  exact CoreArithmeticFieldNs48.core_arithmetic_le_of_prime_lem_86 E h e
end MatrixLinearNs110

namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (C : ℝ)

def ConvexMeasureNs630 : Prop := ∀ {k} (E : WittSubspaceNs624 A k) (ν : ConvexMeasureNs A) (e : ℕ), 2 * E.PolynomialRingsNs1248 ≤ e →
  ∑ v, -d.logSumDef_14 ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_18 ν (E.polynomialRingsDef_1168 e)
def IsLogPrimeSumExistsPred4 : Prop := ∀ {k} (E : WittSubspaceNs624 A k) (e : ℕ), e ≤ 2 * E.PolynomialRingsNs1248 + 1 → 1 ≤ E.PolynomialRingsNs1248 →
  ∑ v, -d.D (E.z v) - C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ d.deg (E.polynomialRingsDef_1168 e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ∧
    ∀ P (E' : ConvexMeasureNs2026.Data2 (A.res P).M k), E.ArtinGaloisNs1788 P E' → ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤ δ P

private theorem log_le_lem_1186 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  gcongr
  exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
theorem log_prime_sum_eventually_lem : ∀ᶠ C in atTop, d.ConvexMeasureNs630 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [CoreArithmeticFieldNs48.log_sum_le_lem_156 E d ν he, log_le_lem_1186 hC E.H e]
private theorem log_sum_le_of_prime_lem_18 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : WittSubspaceNs624 A k) (hR : 1 ≤ E.PolynomialRingsNs1248) {e : ℕ}
    (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
  have := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he s
  rw [Finset.sum_neg_distrib] at this
  linarith [d.nonpos _ (witt_subspace_le_lem_1076 E.toData2 E.fin e), log_le_lem_1186 hC E.H E.PolynomialRingsNs1248]
theorem convex_measure_eventually_lem_88 : ∀ᶠ C in atTop, d.IsLogPrimeSumExistsPred4 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.artin_galois_prop_lem_36 E e) (CoreArithmeticFieldNs48.core_arithmetic_mem_lem_2 E e),
    fun P => ENNReal.toReal_nonneg, log_sum_le_of_prime_lem_18 d hC E hR he,
    fun P E' h => CoreArithmeticFieldNs48.core_arithmetic_le_of_prime_lem_78 E d h e⟩
  have := CoreArithmeticFieldNs48.log_sum_le_of_prime_lem_22 E d hR he ∅
  simp only [Finset.sum_empty, add_zero] at this
  linarith [log_le_lem_1186 hC E.H E.PolynomialRingsNs1248]
theorem convex_measure_eventually_lem_76 : ∀ᶠ C in atTop, d.IsLogPrimeSumExistsPred6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨CoreArithmeticFieldNs48.IsSumPrimeExistsPred2 E, CoreArithmeticFieldNs48.prime_sum_le_lem_24 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => CoreArithmeticFieldNs48.convex_measure_eq_lem_6788 E h hp hp',
      fun p hp => CoreArithmeticFieldNs48.convex_measure_le_lem_1270 E h hp⟩⟩
  refine (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (CoreArithmeticFieldNs48.sum_le_of_prime_lem_10 E d P)
    (Real.log_natCast_nonneg _)).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j hj => by
    simp at hj; exact log_sum_le_of_prime_lem_18 d hC E (by omega) (by omega) s).trans ?_
  simp [mul_add]
end ConvexMeasureNs62
end PlacedTensorLiouville
