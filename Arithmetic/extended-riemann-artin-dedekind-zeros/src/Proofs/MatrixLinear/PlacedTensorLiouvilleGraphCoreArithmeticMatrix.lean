module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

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
  ext k (i | k')
  · simp [core_arithmetic_prop_of_matrix_log_lem]
  · by_cases h : k = k' <;> simp [core_arithmetic_prop_of_matrix_log_lem, h]

section Graph
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev matrix_linear_prop_lem_2 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ ⊓ tensorLiouvilleDef_10 (core_arithmetic_prop_of_matrix_log_lem t) ⊥

omit [DecidableEq ι] in
theorem matrix_linear_iff_lem_18 {x : ι ⊕ κ → M.W} : x ∈ (matrix_linear_prop_lem_2 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arithmeticAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212, Submodule.mem_top,
    true_and, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, core_arithmetic_prop_of_matrix_log_lem, matrix_eq_lem_122, polynomial_rings_eq_lem_5172,
    core_arithmetic_eq_lem_248, add_neg_eq_zero]

theorem core_arithmetic_eq_lem_18762 : (matrix_linear_prop_lem_2 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.tensorLiouvilleDef_10 t := by
  refine CoreArithmeticNs170.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (matrix_linear_iff_lem_18 t Λ).1 hx
    rwa [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero, h₂]
  · refine ⟨Sum.elim y (arithmeticAction M.W t y), (matrix_linear_iff_lem_18 t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]; rfl

theorem matrix_eq_lem_918 : matrix_linear_prop_lem_2 t Λ ⊓ tensorLiouvilleDef_10 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122] using hp
  have hx := h0 ▸ (matrix_linear_iff_lem_18 t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem core_arithmetic_eq_lem_23932 : ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_2 t Λ) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (Λ.tensorLiouvilleDef_10 t) := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), core_arithmetic_eq_lem_18762, matrix_eq_lem_918, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    add_zero]

omit [DecidableEq ι] in
theorem matrix_eq_lem_176 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ).map (core_arithmetic_prop_of_matrix_log_lem t) = ⊤ := by
  rw [core_arithmetic_prop_of_matrix_log_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_624, h, top_sup_eq]
end Graph

variable {A : MatrixLinearNs110} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem prime_eq_lem_182 (Λ : A.M.Sub κ) : card_eq_lem_12 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) = matrix_linear_prop_lem_2 (matrixMatrixDef_262 ℚ t) Λ := by
  rw [MatrixLinearNs110.card_eq_lem_12, matrix_abs_lt_lem_44]

theorem core_arithmetic_prop_of_prime_lem_100 (d : ConvexMeasureNs62 A) (hΛ : A.ConvexMeasureNs104 Λ) (P : Nat.Primes) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((A.red P Λ).tensorLiouvilleDef_10 (matrixMatrixDef_262 _ t)) - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) ≤
      A.matrixMatrixPrimeDef_2 P (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := matrix_linear_prop_lem_1388 ⊤ Λ with hS
  have hQ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) S
  rw [show S ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) ⊥ = card_eq_lem_12 (core_arithmetic_prop_of_matrix_log_lem t) S from rfl, hS, prime_eq_lem_182, core_arithmetic_eq_lem_23932, ← hS] at hQ
  have h_step_hyp_26672 : A.red P S = (⊤ : (A.res P).M.Sub ι).convex_measure_eq_lem_4092 (A.red P Λ) := by
    rw [hS, matrix_linear_prop_lem_1388, A.matrix_linear_eq_of_finrank_lem_2, MatrixLinearNs110.witt_subspace_eq_lem_2762]
  have hK := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 _ (core_arithmetic_prop_of_matrix_log_lem t)) (A.red P S)
  rw [matrix_abs_lt_lem_44, h_step_hyp_26672, core_arithmetic_eq_lem_23932, ← h_step_hyp_26672, ← matrix_abs_lt_lem_44, A.convex_measure_eq_lem_6836] at hK
  have hr := ENNReal.toReal_mono (MatrixLinearNs110.log_ne_zero_of_matrix_lem P
    (d.summable _ _ (MatrixLinearNs110.convex_measure_eq_lem_7706 MatrixLinearNs110.convex_measure_eq_lem_3958 hΛ))) (A.convex_measure_le_of_matrix_lem_34 P (core_arithmetic_prop_of_matrix_log_lem t) S).2
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 (A.convex_measure_le_of_matrix_lem_34 P (core_arithmetic_prop_of_matrix_log_lem t) S).1, A.convex_measure_eq_lem_6836] at hr
  rw [MatrixLinearNs110.matrix_ne_lem_22]; linarith

variable (d : ConvexMeasureNs62 A) (ν : ConvexMeasureNs A)

theorem card_le_lem_612 (hΛ : A.ConvexMeasureNs104 Λ) : d.logSumDef_18 ν (card_eq_lem_12 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)) ≤
    d.logSumDef_18 ν (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub ι) + coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  have hG := MatrixLinearNs110.convex_measure_eq_of_matrix_lem_150 (core_arithmetic_prop_of_matrix_log_lem t) (MatrixLinearNs110.convex_measure_eq_lem_7706 MatrixLinearNs110.convex_measure_eq_lem_3958 hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : matrixMatrixDef_262 ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.log_sum_le_of_matrix_prime_lem ν p hG ∅ (Finset.disjoint_empty_left _)
  have core_arithmetic_eq_lem_15176 := d.matrix_card_le_lem_20 hG
  rw [← d.matrix_linear_eq_of_matrix_lem_1194 hG, hp] at h
  rw [prime_eq_lem_182] at h core_arithmetic_eq_lem_15176 ⊢
  rw [MatrixLinearNs110.card_eq_lem_12, MatrixLinearNs110.IsAbsExistsPred156, hp, matrix_eq_lem_918, core_arithmetic_eq_lem_18762, d.convex_measure_eq_zero_lem_26] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def matrix_linear_le_lem_536 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * coreArithmeticDef_2634 (m + 2 * n)

theorem log_card_le_of_prime_disjoint_lem (hΛ : A.ConvexMeasureNs104 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.logSumDef_18 ν Λ - d.logSumDef_18 ν (IsAbsExistsPred156 (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (core_arithmetic_prop_of_matrix_log_lem t) (matrix_linear_prop_lem_1388 ⊤ Λ) -
      matrix_linear_le_lem_536 (Fintype.card ι) (Fintype.card κ) N ≤ d.logSumDef_18 ν (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) : A.M.Sub ι) := by
  have hS := MatrixLinearNs110.convex_measure_eq_lem_7706 (MatrixLinearNs110.convex_measure_eq_lem_3958 (ι := ι)) hΛ
  have h := d.log_sum_le_of_matrix_prime_lem ν (core_arithmetic_prop_of_matrix_log_lem t) hS s hs
  have hk := card_le_lem_612 t d ν hΛ
  have hn : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) N := by
    rw [matrix_abs_lt_lem_44]; rintro k (i | k')
    · simpa [core_arithmetic_prop_of_matrix_log_lem] using ht k i
    · by_cases e : k = k' <;> simp [core_arithmetic_prop_of_matrix_log_lem, e, hN, zero_le_one.trans hN]
  have core_arithmetic_eq_lem_15176 := d.matrix_linear_le_of_matrix_lem_64 hS (by linarith) hn
  rw [d.matrix_linear_eq_of_matrix_lem_1194 hS, Fintype.card_sum, add_assoc, ← two_mul] at core_arithmetic_eq_lem_15176
  have hl := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (M := A.M) (le_top : (matrix_linear_prop_lem_1388 ⊤ Λ).map (matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_log_lem t)) ≤ ⊤)
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) :=
    mono_abs_le_lem_30 (by omega)
  rw [d.convex_measure_eq_lem_4464 ν MatrixLinearNs110.convex_measure_eq_lem_3958 hΛ, d.matrix_eq_zero_lem_238, zero_add] at h
  unfold matrix_linear_le_lem_536
  linarith

end CoreArithmeticFieldNs48
end PlacedTensorLiouville
