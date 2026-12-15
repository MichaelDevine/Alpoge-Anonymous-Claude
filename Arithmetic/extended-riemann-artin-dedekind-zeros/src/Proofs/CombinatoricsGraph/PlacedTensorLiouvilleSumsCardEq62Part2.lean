module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem card_eq_lem_62 (S T : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => S : M.Sub (ι × J)) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => T) =
      Fintype.card J * ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ← submodule_eq_lem_424, ← submodule_eq_lem_58, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem combinatorics_graph_eq_lem_768 (S T : M.Sub κ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 T) = ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ← matrix_linear_eq_lem_3912, matrix_linear_eq_lem_5138, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_204, sup_idem, inf_idem]
  ring
end Sums

def IsLogPrimeEqPred (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * coreArithmeticDef_2634 (m + n)

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {I : Nat.Primes → Type}

structure CombinatoricsGraphSumsNs2 (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.ConvexMeasureNs104 S
  nonneg : ∀ P, 0 ≤ ε P
  sum_le_lem_506 : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  sum_ne_zero_of_abs_lem : ∀ P i, ConvexMeasureNs2062.convexMeasureDef_34 (A.red P S) (X P i) ≤ 2 * ε P

theorem log_card_le_of_matrix_prime_lem {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P t S * Real.log P - IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (IsAbsExistsPred156 t S) + d.deg (card_eq_lem_12 t S) := by
  have convex_measure_eq_lem_7024 := d.log_sum_le_of_matrix_prime_lem (ConvexMeasureNs.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.convex_measure_eq_lem_5944] at convex_measure_eq_lem_7024
  have law := d.matrix_linear_le_of_matrix_lem_64 hS (zero_lt_one.trans_le hN) ht
  rw [d.matrix_linear_eq_of_matrix_lem_1194 hS] at law
  have rank : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) ≤ Fintype.card κ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq (by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one])
  simp only [IsLogPrimeEqPred, mul_comm (A.matrixMatrixPrimeDef_2 _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace CombinatoricsGraphSumsNs2
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : CombinatoricsGraphSumsNs2 d S X ε β) (le : β ≤ β') : CombinatoricsGraphSumsNs2 d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.sum_le_lem_506 s).trans le, h.sum_ne_zero_of_abs_lem⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : CombinatoricsGraphSumsNs2 d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    CombinatoricsGraphSumsNs2 d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.sum_le_lem_506, fun P i => by rw [eq]; exact h.sum_ne_zero_of_abs_lem P i⟩
theorem log_prime_sum_le_lem_22 (h : CombinatoricsGraphSumsNs2 d S X ε β) : -d.deg S ≤ β := by
  simpa using h.sum_le_lem_506 ∅
theorem log_card_sum_le_lem_2 (h : CombinatoricsGraphSumsNs2 d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sum_le_lem_506 s, d.nonpos S h.word]
theorem card_eq_lem_300 (h : CombinatoricsGraphSumsNs2 d S X ε β) (J : Type) [Fintype J] :
    CombinatoricsGraphSumsNs2 d (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨convex_measure_prop_lem_1702 fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.sum_eq_lem_538 fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.sum_le_lem_506 s) c0]
  · rw [matrix_linear_eq_of_prime_lem_100, card_eq_lem_62]
    nlinarith [mul_le_mul_of_nonneg_left (h.sum_ne_zero_of_abs_lem P i) c0]
theorem combinatorics_graph_eq_lem_6318 (h : CombinatoricsGraphSumsNs2 d S X ε β) (κ : Type) [Fintype κ] :
    CombinatoricsGraphSumsNs2 d (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).convex_measure_eq_lem_4092 (X P i)) ε β := by
  refine ⟨convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_3958 h.word, d.matrix_log_prime_eq_zero_lem, zero_add]
    exact h.sum_le_lem_506 s
  · simp only [matrix_linear_prop_lem_1388, A.matrix_linear_eq_of_finrank_lem_2, witt_subspace_eq_lem_2762, combinatorics_graph_eq_lem_768]
    exact h.sum_ne_zero_of_abs_lem P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem IsAbsExistsPred156 (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    CombinatoricsGraphSumsNs2 d (IsAbsExistsPred156 t S) (fun P i => (X P i).map (matrixMatrixDef_262 _ t)) (fun P => ε P + A.matrixMatrixPrimeDef_2 P t S)
      (β + IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨matrix_eq_lem_2464 _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_le_lem_506 s, log_card_le_of_matrix_prime_lem d h.word t hN ht s, d.nonpos _ (convex_measure_eq_of_matrix_lem_150 t h.word)]
  · refine (le_add_of_nonneg_right (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)).trans ((witt_subspace_le_of_matrix_lem_12 P t S (X P i)
      (log_ne_zero_of_matrix_lem P (d.summable t S h.word))).trans ?_)
    linarith [h.sum_ne_zero_of_abs_lem P i]
theorem card_eq_lem_12 (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    CombinatoricsGraphSumsNs2 d (card_eq_lem_12 t S) (fun P i => X P i ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥) (fun P => ε P + A.matrixMatrixPrimeDef_2 P t S)
      (β + IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨convex_measure_eq_of_matrix_lem_150 t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_le_lem_506 s, log_card_le_of_matrix_prime_lem d h.word t hN ht s, d.nonpos _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)).trans ((witt_subspace_le_of_matrix_lem_12 P t S (X P i)
      (log_ne_zero_of_matrix_lem P (d.summable t S h.word))).trans ?_)
    linarith [h.sum_ne_zero_of_abs_lem P i]
private theorem matrix_eq_lem_1610 (R : Type) [CommRing R] [DecidableEq κ] :
    matrixMatrixDef_262 R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem tensorLiouvilleDef_10 (t : Matrix ι κ ℤ) (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    ∃ ε', CombinatoricsGraphSumsNs2 d (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub κ) (fun P i => (X P i).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t)) ε'
      (β + IsLogPrimeEqPred (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        IsLogPrimeEqPred (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.combinatorics_graph_eq_lem_6318 κ).card_eq_lem_12 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) hN (by
    rintro k (i | j)
    · simpa [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem] using ht k i
    · simp [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).IsAbsExistsPred156 (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [CoreArithmeticFieldNs48.prime_eq_lem_182, MatrixLinearNs110.IsAbsExistsPred156, matrix_eq_lem_1610, CoreArithmeticFieldNs48.core_arithmetic_eq_lem_18762,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [CoreArithmeticFieldNs48.matrix_abs_lt_lem_44, matrix_eq_lem_1610]
  exact (CoreArithmeticFieldNs48.core_arithmetic_eq_lem_18762 _ _).symm
end CombinatoricsGraphSumsNs2
end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
