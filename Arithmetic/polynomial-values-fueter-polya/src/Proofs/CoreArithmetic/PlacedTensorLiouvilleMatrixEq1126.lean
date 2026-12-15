module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_eq_lem_1126 : matrixMatrixDef_262 ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (matrixMatrixDef_262 ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_abs_lt_lem_32 : matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem matrix_linear_prop_lem_2 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    IsAbsExistsPred156 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) =
            Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r) ∧
      card_eq_lem_12 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)) = ⊥ := by
  have prop_fld_846 : ∀ {x}, x ∈ (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        arithmeticAction A.M.W (matrixMatrixDef_262 ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [card_eq_lem_12, matrix_eq_lem_1126, matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_122, core_arithmetic_eq_lem_248,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [matrix_abs_lt_lem_32, matrix_eq_lem_122, core_arithmetic_eq_lem_248, matrix_eq_zero_lem_84, add_zero]
  refine ⟨submodule_iff_lem_212 fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := prop_fld_846.1 hx
    rw [fst]
    exact ⟨h₁, matrix_linear_iff_of_matrix_lem.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-arithmeticAction A.M.W (matrixMatrixDef_262 ℚ r) y), prop_fld_846.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2)
    have h₂ := (prop_fld_846.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem matrix_eq_of_card_lem_2 (h : ConvexMeasureNs826.matrixLinearDef_900 Γ + ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 (Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r)) + Fintype.card κ) :
    IsAbsExistsPred156 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S) = ⊤ := by
  have h₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (fromCols r (1 : Matrix κ κ ℤ))) (matrix_linear_prop_lem_1388 Γ S)
  have h₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (card_eq_lem_12 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S))
  have e₁ := congrArg ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_2 r Γ S).1
  have e₂ := congrArg ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_2 r Γ S).2
  rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at e₂
  rw [ConvexMeasureNs826.convex_measure_eq_lem_204] at h₁
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top ?_
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass]
  linarith

theorem matrix_log_le_of_prime_lem (ν : ConvexMeasureNs A) (hΓ : A.ConvexMeasureNs104 Γ) (hS : A.ConvexMeasureNs104 S)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.logSumDef_18 ν Γ + d.logSumDef_18 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix κ κ ℤ)) (matrix_linear_prop_lem_1388 Γ S) +
        ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q - d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ S) (fromCols (matrixMatrixDef_262 ℚ r) (q • 1)) -
        coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ d.logSumDef_18 ν (Γ ⊓ S.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ r)) := by
  have hsum := convex_measure_eq_lem_7706 hΓ hS
  have hK := convex_measure_eq_of_matrix_lem_150 (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.log_sum_le_of_matrix_prime_lem ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.log_sum_le_of_matrix_prime_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.matrix_eq_lem_1224 hΓ hS (matrixMatrixDef_262 ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.matrix_card_le_lem_20 (convex_measure_eq_lem_690 hsum (matrix_eq_lem_860 (fromCols (matrixMatrixDef_262 ℚ r) (q • (1 : Matrix κ κ ℚ))) convex_measure_eq_lem_6724))
  rw [top, d.matrix_eq_zero_lem_238, d.convex_measure_eq_lem_4464 ν hΓ hS, ← d.matrix_linear_eq_of_matrix_lem_1194 hsum, matrix_eq_lem_1126] at h₁
  rw [(matrix_linear_prop_lem_2 r Γ S).1, (matrix_linear_prop_lem_2 r Γ S).2, d.convex_measure_eq_zero_lem_26, Finset.sum_empty, ← d.matrix_linear_eq_of_matrix_lem_1194 hK, matrix_abs_lt_lem_32] at h₂
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem, abs_of_pos (Rat.cast_pos.2 hq), ← matrix_eq_lem_1126] at scale
  rw [← matrix_eq_lem_1126] at h₁
  linarith

end CoreArithmeticNs1568
end PlacedTensorLiouville
