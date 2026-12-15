import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2
import Proofs.WittSubspace.WittSubspaceNs334SumPrime2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Matrix

namespace MatrixLinearNs1594

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_eq_lem_2366 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    matrixDef_212 κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, matrixDef_212]

theorem matrix_eq_lem_1516 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem matrix_le_lem_178 [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem matrix_le_lem_120 (A : ConvexMeasureReductionNs) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ) ≤
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matrixMatrixDef_262 A.F (c • matrixDef_774 κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arithmeticAction A.M.W (matrixMatrixDef_262 A.F t) x = 0 := (Submodule.mem_bot A.F).1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hx.2)
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [matrix_eq_lem_788, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [matrix_sum_iff_lem_12, Pi.zero_apply, matrixMatrixDef_262, Matrix.map_apply] at this
    simpa [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774] using this
  · simp only [matrix_sum_iff_lem_12, matrixMatrixDef_262, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [matrixDef_774, one_apply]

end MatrixLinearNs1594

open MatrixLinearNs1594 in
theorem matrix_linear_prop_lem_1444 (mul : CoreArithmeticNs56.CoreArithmeticNs3772) (IsAbsExistsPred156 : CoreArithmeticNs56.CoreArithmeticNs2506) (proj : CoreArithmeticNs56.MatrixLinearNs2576)
    (smul : CoreArithmeticNs56.IsLogAbsNeZeroPred2) (congr : CoreArithmeticNs56.IsMatrixLePred14) : MatrixLinearNs1594 := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change CoreArithmeticNs56.combinatorics_graph_le_lem_16 A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have det_exists_lem_30 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf hS (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ))
  have hmul := mul A (matrixDef_212 κ ι) g S hS
  rw [matrix_eq_lem_2366, congr A g ((q : ℤ) • matrixDef_774 κ ι) _ (matrix_le_lem_120 A t _ S),
      smul A _ _ det_exists_lem_30 hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have h_step_hyp_6472 := IsAbsExistsPred156 A g (fromCols 0 1) (q : ℤ) q S hS hq' (matrix_eq_lem_1516 t _)
      (matrix_le_lem_178 ht)
  have h_eq_hyp_4572 := proj A (S.map (matrixMatrixDef_262 A.F g)) (CoreArithmeticNs170.ConvexMeasureNs104.map _ hS)
  have hrows := CombinatoricsGraphNs838.log_card_le_of_matrix_lem_4 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := CombinatoricsGraphNs838.log_abs_le_lem_70 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := CombinatoricsGraphNs838.log_abs_le_lem_14 (Fintype.card (κ ⊕ ι))
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 A.F t) S, add_mul] at h_step_hyp_6472
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs3648

theorem log_abs_le_lem_138 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end CoreArithmeticNs3648

theorem core_arithmetic_eq_lem_15242 (artinGaloisDef_1432 : CoreArithmeticNs2226.IsLogPrimeSumLePred6) : CoreArithmeticNs3648 := by
  intro A k E e he hR
  have h := artinGaloisDef_1432 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := CoreArithmeticNs3648.log_abs_le_lem_138 E.H E.PolynomialRingsNs1248 hR
  have hsq : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end
