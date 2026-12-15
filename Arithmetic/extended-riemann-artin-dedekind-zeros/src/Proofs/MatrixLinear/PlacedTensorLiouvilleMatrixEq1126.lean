module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_eq_lem_1126 : matrixMatrixDef_262 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (matrixMatrixDef_262 ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_abs_lt_lem_32 : matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem matrix_linear_prop_lem_2 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    IsAbsExistsPred156 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) =
            Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r) ∧
      card_eq_lem_12 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) = ⊥ := by
  simp only [IsAbsExistsPred156, card_eq_lem_12, matrix_linear_prop_lem_1388, matrix_abs_lt_lem_32, matrix_eq_lem_1126]
  refine ⟨CoreArithmeticNs170.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem,
      CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-arithmeticAction _ (matrixMatrixDef_262 ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10,
      Submodule.mem_bot, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem matrix_eq_of_card_lem_2
    (h : ConvexMeasureNs826.matrixLinearDef_900 Γ + ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 (Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r)) + Fintype.card κ) :
    IsAbsExistsPred156 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := matrix_linear_prop_lem_2 r Γ S
  have e₁ : ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_1388 Γ S) = ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) +
      ConvexMeasureNs826.matrixLinearDef_900 (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 _ _
  have e₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S))
  rw [show CoreArithmeticNs170.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at e₂
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top ?_
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass, mul_one]
  linarith [ConvexMeasureNs826.convex_measure_eq_lem_204 Γ S]
theorem matrix_log_le_of_prime_lem (ν : ConvexMeasureNs A) (hΓ : A.ConvexMeasureNs104 Γ) (hS : A.ConvexMeasureNs104 S)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.logSumDef_18 ν Γ + d.logSumDef_18 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (matrix_linear_prop_lem_1388 Γ S) +
        ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q - d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ S) (fromCols (matrixMatrixDef_262 ℚ r) (q • 1)) -
        coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ d.logSumDef_18 ν (Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r)) := by
  have hX := convex_measure_eq_lem_7706 hΓ hS
  have hK := convex_measure_eq_of_matrix_lem_150 (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := matrix_linear_prop_lem_2 r Γ S
  have a := d.log_sum_le_of_matrix_prime_lem ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.log_sum_le_of_matrix_prime_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.matrix_linear_eq_of_matrix_lem_1194 hX, matrix_eq_lem_1126, top, d.matrix_eq_zero_lem_238, d.convex_measure_eq_lem_4464 ν hΓ hS] at a
  rw [← d.matrix_linear_eq_of_matrix_lem_1194 hK, matrix_abs_lt_lem_32, h₁, h₂, d.convex_measure_eq_zero_lem_26, Finset.sum_empty] at b
  have c := d.matrix_eq_lem_1224 hΓ hS (matrixMatrixDef_262 ℚ r) 1 hq.ne'
  have e := d.matrix_card_le_lem_20 (convex_measure_eq_lem_690 hX (matrix_eq_lem_860 (fromCols (matrixMatrixDef_262 ℚ r) (q • 1)) convex_measure_eq_lem_6724))
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [card_eq_lem_12, matrix_eq_lem_1126] at a b
  linarith
end CoreArithmeticNs1568
end PlacedTensorLiouville
