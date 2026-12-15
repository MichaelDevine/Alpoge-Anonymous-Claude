module

public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleStepMatrix920

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable (A : MatrixLinearNs110)

open Classical in
def IsMatrixAbsEqPred {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive ConvexMeasureNs846 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : ConvexMeasureNs846 ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      ConvexMeasureNs846 ι' (IsAbsExistsPred156 (IsMatrixAbsEqPred e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      ConvexMeasureNs846 ι S a c (A.logPrimeSumDef_10 (IsMatrixAbsEqPred e v) S + X)
        (y + a (e none) * (ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (IsMatrixAbsEqPred e v) S)) - Real.log (1 + c (e none)))

def sumDef_354 {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * ConvexMeasureNs826.matrixLinearDef_900 (U j) + Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem convex_measure_prop_lem_1256 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    CoreArithmeticNs872.MatrixLinearNs30 (IsMatrixAbsEqPred e v) (CoreArithmeticNs872.matrixDef_920 e) (CoreArithmeticNs872.matrixDef_308 e v) (CoreArithmeticNs872.matrixDef_732 e) where
  SchemesCurvesStruct118 := by
    ext j j'
    simp [Matrix.mul_apply, CoreArithmeticNs872.matrixDef_920, IsMatrixAbsEqPred, Matrix.one_apply]
  val_fld_412 := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, CoreArithmeticNs872.matrixDef_300, CoreArithmeticNs872.matrixDef_308, IsMatrixAbsEqPred]
  matrix_linear_mem_lem_64 := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, CoreArithmeticNs872.matrixDef_920, CoreArithmeticNs872.matrixDef_300, CoreArithmeticNs872.matrixDef_308, CoreArithmeticNs872.matrixDef_732, IsMatrixAbsEqPred, Matrix.one_apply]

private theorem ConvexMeasureNs846.unfold (h : A.ConvexMeasureNs846 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), CoreArithmeticNs872.CoreArithmeticStepNs S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, CoreArithmeticNs872.CoreArithmeticStepNs.witt_subspace_exists_lem_2 S a c⟩
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, CoreArithmeticNs872.CoreArithmeticStepNs.computable_eq_lem_6 e (convex_measure_prop_lem_1256 e v) core_arithmetic_eq_lem_15176 h⟩

theorem ConvexMeasureNs846.log_card_le_lem_12 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4) (h : A.ConvexMeasureNs846 ι (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.sumDef_354 U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.log_card_le_lem_12 hU

omit [Fintype ι] in
private theorem convex_measure_eq_of_matrix_lem_128 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * matrixDef_274 R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [matrixDef_274, hk.symm]) (by simp)]
  simp [matrixDef_274]

private theorem convex_measure_le_lem_2204 (e : ι ≃ κ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (combinatoricsGraphDef_24 e S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (combinatoricsGraphDef_24 e S) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := fun e S => by
    rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixDef_274 ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : combinatoricsGraphDef_24 e.symm (combinatoricsGraphDef_24 e S) = S := by
    classical
    have one : matrixDef_274 ℚ e.symm * matrixDef_274 ℚ e = 1 := by
      rw [convex_measure_eq_of_matrix_lem_128]
      ext i j
      simp [matrixDef_274, Matrix.one_apply, eq_comm]
    rw [combinatoricsGraphDef_24, combinatoricsGraphDef_24, CoreArithmeticNs872.matrix_eq_lem_46, one, CoreArithmeticNs872.matrix_eq_lem]
  simpa only [back] using le e.symm (combinatoricsGraphDef_24 e S)

theorem ConvexMeasureNs846.combinatoricsGraphDef_24 (h : A.ConvexMeasureNs846 ι S a c X y) (e : ι ≃ κ) :
    A.ConvexMeasureNs846 κ (combinatoricsGraphDef_24 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact ConvexMeasureNs846.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y core_arithmetic_eq_lem_15176 h _ =>
    have h_step_hyp_6472 : IsAbsExistsPred156 (IsMatrixAbsEqPred (p.trans e) v) (MatrixLinearNs110.combinatoricsGraphDef_24 e S) = IsAbsExistsPred156 (IsMatrixAbsEqPred p v) S := by
      rw [IsAbsExistsPred156, MatrixLinearNs110.combinatoricsGraphDef_24, CoreArithmeticNs872.matrix_eq_lem_46, convex_measure_eq_of_matrix_lem_128]
      congr 1
      ext j k
      simp [IsMatrixAbsEqPred]
    have h_eq_hyp_2368 : A.logPrimeSumDef_10 (IsMatrixAbsEqPred (p.trans e) v) (MatrixLinearNs110.combinatoricsGraphDef_24 e S) = A.logPrimeSumDef_10 (IsMatrixAbsEqPred p v) S :=
      tsum_congr fun ℓ => congrArg _ (witt_subspace_eq_of_matrix_lem_4 ℓ e (Equiv.refl ι') (IsMatrixAbsEqPred p v) S)
    have := ConvexMeasureNs846.step (p.trans e) v (MatrixLinearNs110.combinatoricsGraphDef_24 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using core_arithmetic_eq_lem_15176) (by simpa [h_step_hyp_6472] using h)
    simpa [h_step_hyp_6472, h_eq_hyp_2368, convex_measure_le_lem_2204] using this

theorem ConvexMeasureNs846.shift (h : A.ConvexMeasureNs846 ι S a c X y) (α : ℝ) :
    A.ConvexMeasureNs846 ι S (fun j => a j + α) c X (y + α * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  induction h with
  | nil ι S a c =>
    rw [CoreArithmeticNs872.core_arithmetic_eq_lem_10002 S ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, mul_zero, add_zero]
    exact ConvexMeasureNs846.nil ι _ _ _
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    have := ConvexMeasureNs846.step e v S (fun j => a j + α) c X _ (by simpa using core_arithmetic_eq_lem_15176) ih
    convert this using 1
    ring

private theorem log_le_lem_1452 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem ConvexMeasureNs846.count_2 (h : A.ConvexMeasureNs846 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.ConvexMeasureNs846 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, ConvexMeasureNs846.nil ι _ _ _⟩
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, ConvexMeasureNs846.step e v S a (fun j => c j + c' j) X y' core_arithmetic_eq_lem_15176 (by simpa only [add_right_comm] using h)⟩
    have := log_le_lem_1452 (c (e none)) (c' (e none))
    rw [CoreArithmeticNs872.sum_eq_lem_1376 e]
    linarith

end MatrixLinearNs110
end PlacedTensorLiouville
