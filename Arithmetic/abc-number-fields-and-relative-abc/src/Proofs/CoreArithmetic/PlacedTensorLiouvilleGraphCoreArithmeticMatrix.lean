module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticFieldNs48
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def core_arithmetic_prop_of_matrix_log_lem {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_abs_lt_lem_44 (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (core_arithmetic_prop_of_matrix_log_lem t) = core_arithmetic_prop_of_matrix_log_lem (matrixMatrixDef_262 R t) := by
  ext k (i | j) <;> simp [core_arithmetic_prop_of_matrix_log_lem, one_apply]

section Graph
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev matrix_linear_prop_lem_2 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ ⊓ tensorLiouvilleDef_10 (core_arithmetic_prop_of_matrix_log_lem t) ⊥

omit [DecidableEq ι] in
theorem matrix_linear_iff_lem_18 {x : ι ⊕ κ → M.W} : x ∈ (matrix_linear_prop_lem_2 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, submodule_iff_lem_4, true_and, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, core_arithmetic_prop_of_matrix_log_lem, matrix_eq_lem_122, polynomial_rings_eq_lem_5172, core_arithmetic_eq_lem_248,
    add_neg_eq_zero]

theorem core_arithmetic_eq_lem_18762 : (matrix_linear_prop_lem_2 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.tensorLiouvilleDef_10 t := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_18, matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (arithmeticAction M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem matrix_eq_lem_918 : matrix_linear_prop_lem_2 t Λ ⊓ tensorLiouvilleDef_10 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 ?_
  obtain ⟨hx, h₀⟩ := matrix_linear_iff_lem_16.1 hx
  rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero] at h₀
  have h₁ := ((matrix_linear_iff_lem_18 t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem core_arithmetic_eq_lem_23932 : ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_2 t Λ) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (Λ.tensorLiouvilleDef_10 t) := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), core_arithmetic_eq_lem_18762, matrix_eq_lem_918, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

omit [DecidableEq ι] in
theorem matrix_eq_lem_176 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ).map (core_arithmetic_prop_of_matrix_log_lem t) = ⊤ := by
  rw [core_arithmetic_prop_of_matrix_log_lem, matrix_eq_lem_624, h, top_sup_eq]
end Graph

variable {A : MatrixLinearNs110} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem prime_eq_lem_182 (Λ : A.M.Sub κ) : card_eq_lem_12 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) = matrix_linear_prop_lem_2 (matrixMatrixDef_262 ℚ t) Λ := by
  rw [card_eq_lem_12, matrix_abs_lt_lem_44]

theorem core_arithmetic_prop_of_prime_lem_100 (d : ConvexMeasureNs62 A) (hΛ : A.ConvexMeasureNs104 Λ) (P : Nat.Primes) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P Λ).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t)) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) ≤
      A.matrixMatrixPrimeDef_2 P (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.convex_measure_le_of_matrix_lem_34 P (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)
  have image := ENNReal.toReal_mono (log_ne_zero_of_matrix_lem P (d.summable (core_arithmetic_prop_of_matrix_log_lem t) _ (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hΛ))) hrel
  have below := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub ι) Λ)
  have above := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (core_arithmetic_prop_of_matrix_log_lem t)) (A.red P (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub ι) Λ))
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 hle, A.convex_measure_eq_lem_6836, ← matrix_ne_lem_22] at image
  rw [A.convex_measure_eq_lem_6836] at above
  rw [← core_arithmetic_eq_lem_23932, ← core_arithmetic_eq_lem_23932, matrix_linear_prop_lem_2, matrix_linear_prop_lem_2, ← matrix_abs_lt_lem_44, ← matrix_abs_lt_lem_44, ← witt_subspace_eq_lem_2762 P, ← A.matrix_linear_eq_of_finrank_lem_2]
  linarith

variable (d : ConvexMeasureNs62 A) (ν : ConvexMeasureNs A)

theorem card_le_lem_612 (hΛ : A.ConvexMeasureNs104 Λ) : d.logSumDef_18 ν (card_eq_lem_12 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)) ≤
    d.logSumDef_18 ν (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub ι) + coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  have hK := convex_measure_eq_of_matrix_lem_150 (core_arithmetic_prop_of_matrix_log_lem t) (convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hΛ)
  have cast : matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have convex_measure_eq_lem_7024 := d.log_sum_le_of_matrix_prime_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matrix_card_le_lem_20 hK
  rw [← cast, d.matrix_linear_eq_of_matrix_lem_1194 hK] at cut
  rw [prime_eq_lem_182] at convex_measure_eq_lem_7024 cut ⊢
  rw [card_eq_lem_12, IsAbsExistsPred156, cast, matrix_eq_lem_918, core_arithmetic_eq_lem_18762, d.convex_measure_eq_zero_lem_26, Finset.sum_empty] at convex_measure_eq_lem_7024
  linarith

def matrix_linear_le_lem_536 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * coreArithmeticDef_2634 (m + 2 * n)

theorem log_card_le_of_prime_disjoint_lem (hΛ : A.ConvexMeasureNs104 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.logSumDef_18 ν Λ - d.logSumDef_18 ν (IsAbsExistsPred156 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) -
      matrix_linear_le_lem_536 (Fintype.card ι) (Fintype.card κ) N ≤ d.logSumDef_18 ν (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub ι) := by
  have hS : A.ConvexMeasureNs104 (matrix_linear_prop_lem_1388 (⊤ : A.M.Sub ι) Λ) := convex_measure_eq_lem_7706 convex_measure_eq_lem_3958 hΛ
  have norm : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) N := by
    rintro k (i | j)
    · simpa [core_arithmetic_prop_of_matrix_log_lem] using ht k i
    · by_cases h : k = j
      · simpa [core_arithmetic_prop_of_matrix_log_lem, h] using hN
      · simpa [core_arithmetic_prop_of_matrix_log_lem, h] using zero_le_one.trans hN
  have convex_measure_eq_lem_7024 := d.log_sum_le_of_matrix_prime_lem ν (core_arithmetic_prop_of_matrix_log_lem t) hS s hs
  have law := d.matrix_linear_le_of_matrix_lem_64 hS (zero_lt_one.trans_le hN) norm
  have cut := card_le_lem_612 t d ν hΛ
  have rank : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)) ≤ Fintype.card κ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq (by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) := mono_abs_le_lem_30 (by omega)
  rw [d.matrix_linear_eq_of_matrix_lem_1194 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.convex_measure_eq_lem_4464 ν convex_measure_eq_lem_3958 hΛ, d.matrix_eq_zero_lem_238, zero_add] at convex_measure_eq_lem_7024
  rw [matrix_linear_le_lem_536]
  linarith

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
