module

public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleStepMatrix920Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart4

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
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      ConvexMeasureNs846 ι' (IsAbsExistsPred156 (IsMatrixAbsEqPred e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      ConvexMeasureNs846 ι S a c (A.logPrimeSumDef_10 (IsMatrixAbsEqPred e v) S + X)
        (y + a (e none) * (ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (IsMatrixAbsEqPred e v) S)) - Real.log (1 + c (e none)))

def sumDef_354 {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * ConvexMeasureNs826.matrixLinearDef_900 (U j) + Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem convex_measure_prop_lem_1256 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    CoreArithmeticNs872.MatrixLinearNs30 (IsMatrixAbsEqPred e v) (CoreArithmeticNs872.matrixDef_920 e) (CoreArithmeticNs872.matrixDef_308 e v) (CoreArithmeticNs872.matrixDef_732 e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, IsMatrixAbsEqPred, CoreArithmeticNs872.matrixDef_920, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, IsMatrixAbsEqPred, CoreArithmeticNs872.matrixDef_300, CoreArithmeticNs872.matrixDef_308, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, IsMatrixAbsEqPred, CoreArithmeticNs872.matrixDef_920, CoreArithmeticNs872.matrixDef_300, CoreArithmeticNs872.matrixDef_308, CoreArithmeticNs872.matrixDef_732,
        Matrix.one_apply]

private theorem ConvexMeasureNs846.unfold (h : A.ConvexMeasureNs846 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      CoreArithmeticNs872.CoreArithmeticStepNs S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, CoreArithmeticNs872.CoreArithmeticStepNs.witt_subspace_exists_lem_2 S a c⟩
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, CoreArithmeticNs872.CoreArithmeticStepNs.computable_eq_lem_6 e (convex_measure_prop_lem_1256 e v) core_arithmetic_eq_lem_15176 hT⟩

theorem ConvexMeasureNs846.log_card_le_lem_12 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4)
    (h : A.ConvexMeasureNs846 ι (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.sumDef_354 U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.log_card_le_lem_12 hU

omit [Fintype ι] in
private theorem convex_measure_eq_of_matrix_lem_128 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * matrixDef_274 R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, matrixDef_274]

private theorem convex_measure_le_lem_2204 (e : ι ≃ κ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (combinatoricsGraphDef_24 e S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  refine le_antisymm (ConvexMeasureNs826.matrix_le_lem_96 _ _) ?_
  simpa only [MatrixLinearNs2678.matrix_linear_eq_lem_11524 rfl] using ConvexMeasureNs826.matrix_le_lem_96 (matrixDef_274 ℚ e.symm) (combinatoricsGraphDef_24 e S)

theorem ConvexMeasureNs846.combinatoricsGraphDef_24 (h : A.ConvexMeasureNs846 ι S a c X y) (e : ι ≃ κ) :
    A.ConvexMeasureNs846 κ (combinatoricsGraphDef_24 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact ConvexMeasureNs846.nil κ _ _ _
  | step p v S a c X y core_arithmetic_eq_lem_15176 hX =>
    have h₁ : IsAbsExistsPred156 (IsMatrixAbsEqPred (p.trans e) v) (combinatoricsGraphDef_24 e S) = IsAbsExistsPred156 (IsMatrixAbsEqPred p v) S := by
      simp only [IsAbsExistsPred156, combinatoricsGraphDef_24, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      congr 1
      rw [convex_measure_eq_of_matrix_lem_128]
      ext j k
      simp [matrixMatrixDef_262, IsMatrixAbsEqPred]
    have h₂ : A.logPrimeSumDef_10 (IsMatrixAbsEqPred (p.trans e) v) (combinatoricsGraphDef_24 e S) = A.logPrimeSumDef_10 (IsMatrixAbsEqPred p v) S := by
      simp only [logPrimeSumDef_10]
      congr 1
      funext ℓ
      rw [← A.witt_subspace_eq_of_matrix_lem_4 ℓ e (Equiv.refl _) (IsMatrixAbsEqPred p v) S]
      rfl
    have := ConvexMeasureNs846.step (p.trans e) v (combinatoricsGraphDef_24 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using core_arithmetic_eq_lem_15176) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, convex_measure_le_lem_2204] at this
    simpa using this

theorem ConvexMeasureNs846.shift (h : A.ConvexMeasureNs846 ι S a c X y) (α : ℝ) :
    A.ConvexMeasureNs846 ι S (fun j => a j + α) c X (y + α * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  induction h with
  | nil ι S a c =>
    rw [MatrixLinearNs2678.matrix_linear_eq_lem_11300 S ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, mul_zero, add_zero]
    exact ConvexMeasureNs846.nil ι _ _ _
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    convert ConvexMeasureNs846.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [core_arithmetic_eq_lem_15176 j hj]) ih
      using 1
    ring

private theorem log_le_lem_1452 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem ConvexMeasureNs846.count_2 (h : A.ConvexMeasureNs846 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.ConvexMeasureNs846 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, ConvexMeasureNs846.nil ι _ _ _⟩
  | step e v S a c X y core_arithmetic_eq_lem_15176 _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, ConvexMeasureNs846.step e v S a (fun j => c j + c' j) X y' core_arithmetic_eq_lem_15176 ?_⟩
    · have := log_le_lem_1452 (c (e none)) (c' (e none))
      rw [CoreArithmeticNs872.sum_eq_lem_1376 e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end MatrixLinearNs110
end PlacedTensorLiouville
