module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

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
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← submodule_eq_lem_424, ← submodule_eq_lem_58, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem combinatorics_graph_eq_lem_768 (S T : M.Sub κ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 T) = ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← matrix_linear_eq_lem_3912, matrix_linear_eq_lem_5138, ConvexMeasureNs826.convex_measure_eq_lem_204, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def IsLogPrimeEqPred (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * coreArithmeticDef_2634 (m + n)

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {I : Nat.Primes → Type}

structure CombinatoricsGraphSumsNs2 (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.ConvexMeasureNs104 S
  nonneg : ∀ P, 0 ≤ ε P
  sum_le_lem_506 : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  sum_ne_zero_of_abs_lem : ∀ P i, ConvexMeasureNs2062.convexMeasureDef_34 (A.red P S) (X P i) ≤ 2 * ε P

theorem log_card_le_of_matrix_prime_lem {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.matrixMatrixPrimeDef_2 P t S * Real.log P - IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (IsAbsExistsPred156 t S) + d.deg (card_eq_lem_12 t S) := by
  have convex_measure_eq_lem_7024 := d.log_sum_le_of_matrix_prime_lem (ConvexMeasureNs.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.matrix_linear_le_of_matrix_lem_64 hS (zero_lt_one.trans_le hN) ht
  have rank : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) ≤ Fintype.card κ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq (by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.convex_measure_eq_lem_5944, mul_comm (Real.log _) (A.matrixMatrixPrimeDef_2 _ _ _)] at convex_measure_eq_lem_7024
  rw [d.matrix_linear_eq_of_matrix_lem_1194 hS] at law
  rw [IsLogPrimeEqPred]
  linarith

namespace CombinatoricsGraphSumsNs2
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : CombinatoricsGraphSumsNs2 d S X ε β) (le : β ≤ β') : CombinatoricsGraphSumsNs2 d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.sum_le_lem_506 s).trans le, h.sum_ne_zero_of_abs_lem⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : CombinatoricsGraphSumsNs2 d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    CombinatoricsGraphSumsNs2 d S X' ε β :=
  ⟨h.word, h.nonneg, h.sum_le_lem_506, fun P i => eq P i ▸ h.sum_ne_zero_of_abs_lem P i⟩

theorem log_prime_sum_le_lem_22 (h : CombinatoricsGraphSumsNs2 d S X ε β) : -d.deg S ≤ β := by simpa using h.sum_le_lem_506 ∅

theorem log_card_sum_le_lem_2 (h : CombinatoricsGraphSumsNs2 d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sum_le_lem_506 s, d.nonpos S h.word]

theorem card_eq_lem_300 (h : CombinatoricsGraphSumsNs2 d S X ε β) (J : Type) [Fintype J] :
    CombinatoricsGraphSumsNs2 d (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := convex_measure_prop_lem_1702 fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  sum_le_lem_506 s := by
    simp only [d.sum_eq_lem_538 fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.sum_le_lem_506 s) (Nat.cast_nonneg _)
  sum_ne_zero_of_abs_lem P i := by
    rw [matrix_linear_eq_of_prime_lem_100, card_eq_lem_62, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.sum_ne_zero_of_abs_lem P i) (Nat.cast_nonneg _)

theorem combinatorics_graph_eq_lem_6318 (h : CombinatoricsGraphSumsNs2 d S X ε β) (κ : Type) [Fintype κ] :
    CombinatoricsGraphSumsNs2 d (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).convex_measure_eq_lem_4092 (X P i)) ε β where
  word := convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 h.word
  nonneg := h.nonneg
  sum_le_lem_506 s := by
    rw [d.convex_measure_eq_lem_4092 _ _ convex_measure_eq_lem_3958 h.word, d.matrix_log_prime_eq_zero_lem, zero_add]
    exact h.sum_le_lem_506 s
  sum_ne_zero_of_abs_lem P i := by
    rw [matrix_linear_prop_lem_1388, A.matrix_linear_eq_of_finrank_lem_2, witt_subspace_eq_lem_2762, combinatorics_graph_eq_lem_768]
    exact h.sum_ne_zero_of_abs_lem P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem IsAbsExistsPred156 (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    CombinatoricsGraphSumsNs2 d (IsAbsExistsPred156 t S) (fun P i => (X P i).map (matrixMatrixDef_262 _ t)) (fun P => ε P + A.matrixMatrixPrimeDef_2 P t S)
      (β + IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N) where
  word := matrix_eq_lem_2464 _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sum_le_lem_506 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_le_lem_506 s, log_card_le_of_matrix_prime_lem d h.word t hN ht s, d.nonpos _ (convex_measure_eq_of_matrix_lem_150 t h.word)]
  sum_ne_zero_of_abs_lem P i := by
    linarith [witt_subspace_le_of_matrix_lem_12 P t S (X P i) (log_ne_zero_of_matrix_lem P (d.summable t S h.word)), h.sum_ne_zero_of_abs_lem P i,
      ConvexMeasureNs2062.convex_measure_le_lem_3026 (A.red P (card_eq_lem_12 t S)) (X P i ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥)]

theorem card_eq_lem_12 (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    CombinatoricsGraphSumsNs2 d (card_eq_lem_12 t S) (fun P i => X P i ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t) ⊥) (fun P => ε P + A.matrixMatrixPrimeDef_2 P t S)
      (β + IsLogPrimeEqPred (Fintype.card ι) (Fintype.card κ) N) where
  word := convex_measure_eq_of_matrix_lem_150 t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sum_le_lem_506 s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_le_lem_506 s, log_card_le_of_matrix_prime_lem d h.word t hN ht s, d.nonpos _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ t) h.word)]
  sum_ne_zero_of_abs_lem P i := by
    linarith [witt_subspace_le_of_matrix_lem_12 P t S (X P i) (log_ne_zero_of_matrix_lem P (d.summable t S h.word)), h.sum_ne_zero_of_abs_lem P i,
      ConvexMeasureNs2062.convex_measure_le_lem_3026 (A.red P (MatrixLinearNs110.IsAbsExistsPred156 t S)) ((X P i).map (matrixMatrixDef_262 _ t) : (A.res P).M.Sub κ)]

theorem tensorLiouvilleDef_10 (t : Matrix ι κ ℤ) (h : CombinatoricsGraphSumsNs2 d S X ε β) (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    ∃ ε', CombinatoricsGraphSumsNs2 d (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub κ) (fun P i => (X P i).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t)) ε'
      (β + IsLogPrimeEqPred (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        IsLogPrimeEqPred (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t)) N := by
    rintro k (i | j)
    · simpa [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem] using ht k i
    · by_cases h : k = j
      · simpa [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, h] using hN
      · simpa [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      matrixMatrixDef_262 R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have schemes_curves_prop_lem_482 := ((h.combinatorics_graph_eq_lem_6318 κ).card_eq_lem_12 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) hN gate).IsAbsExistsPred156 _ le_rfl proj
  simp only [MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticFieldNs48.prime_eq_lem_182, cast, CoreArithmeticFieldNs48.matrix_abs_lt_lem_44, CoreArithmeticFieldNs48.core_arithmetic_eq_lem_18762, Fintype.card_sum] at schemes_curves_prop_lem_482
  exact ⟨_, schemes_curves_prop_lem_482⟩

end CombinatoricsGraphSumsNs2
end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
