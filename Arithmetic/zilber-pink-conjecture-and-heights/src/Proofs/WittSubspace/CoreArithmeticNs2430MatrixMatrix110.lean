import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs796

variable {p : ℕ} [Fact p.Prime]

def matrixMatrixDef_110 {A : Type} (a b c d : WittSubspaceNs46 p) (w : Matrix Bool A (WittSubspaceNs46 p)) : Matrix Bool A (WittSubspaceNs46 p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem witt_subspace_eq_of_matrix_lem_102 {A : Type} (t : WittSubspaceNs46 p) (w : Matrix Bool A (WittSubspaceNs46 p)) :
    matrixMatrixDef_24 t w = matrixMatrixDef_110 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixMatrixDef_24, matrixMatrixDef_234, matrixMatrixDef_110]

theorem witt_subspace_prop_of_matrix_lem_6 {A : Type} {w : Matrix Bool A (WittSubspaceNs46 p)} (hw : IsFrame w) {a b c d : WittSubspaceNs46 p}
    (h : IsUnit (a * d - b * c)) : IsFrame (matrixMatrixDef_110 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixMatrixDef_110, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have linear_recurrence_eq_lem_486 := key true
  have linear_recurrence_eq_lem_500 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * linear_recurrence_eq_lem_500 - c.coeff 0 * linear_recurrence_eq_lem_486
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * linear_recurrence_eq_lem_486 - b.coeff 0 * linear_recurrence_eq_lem_500
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → towerBound → ZMod (p ^ n)}

theorem witt_subspace_eq_of_matrix_lem_64 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittSubspaceNs46 p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittSubspaceNs46 p) (hαγ : α ≠ γ)
    (h_step_hyp_24042 : ∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun i => a (α, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.wittSubspaceDef_454 Z M a α γ 0 χ hαγ IsConvexMeasureExistsPred82 hM (fun m => by simpa using h_step_hyp_24042 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem witt_subspace_eq_of_matrix_lem_50 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {M M' : Matrix Bool A (WittSubspaceNs46 p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (u : Bool → WittSubspaceNs46 p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u IsConvexMeasureExistsPred82 hM hu

theorem witt_subspace_le_lem_500 (j : Fin n) (m : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (true, i)) m ≤ core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) m := by
  have hr : core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold core_arithmetic_eq_of_matrix_lem_476 wittSubspaceDef_758
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem witt_subspace_eq_of_matrix_lem_116 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {w : Matrix Bool A (WittSubspaceNs46 p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittSubspaceNs46 p} (h : IsUnit (N' - N)) :
    ξ Z (matrixMatrixDef_24 N w) (wittSubspaceDef_758 j) = ξ Z (matrixMatrixDef_110 1 N 1 N' w) (wittSubspaceDef_758 j) := by
  set χ : WittSubspaceNs46 p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_step_hyp_4516 : IsUnit χ := h.unit⁻¹.isUnit
  rw [witt_subspace_eq_of_matrix_lem_102]
  calc ξ Z (matrixMatrixDef_110 1 N 0 1 w) (wittSubspaceDef_758 j) = ξ Z (matrixMatrixDef_110 1 N χ (χ * N') w) (wittSubspaceDef_758 j) :=
        witt_subspace_eq_of_matrix_lem_64 (M := matrixMatrixDef_110 1 N 0 1 w) hξ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_6 hw (by simp)) _ true false χ (by decide)
          (witt_subspace_le_lem_500 j) (by
            funext α l
            cases α
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply]
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixMatrixDef_110 1 N 1 N' w) (wittSubspaceDef_758 j) :=
        witt_subspace_eq_of_matrix_lem_50 (M := matrixMatrixDef_110 1 N 1 N' w) hξ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_6 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_step_hyp_4516])
          (by
            funext α l
            cases α
            · simp [matrixMatrixDef_110]
            · simp [matrixMatrixDef_110]
              ring)

theorem witt_subspace_eq_of_matrix_lem_14 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {w : Matrix Bool A (WittSubspaceNs46 p)}
    {N N' : WittSubspaceNs46 p} (hM : IsFrame (matrixMatrixDef_110 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixMatrixDef_110 1 N' 1 N w) a = ξ Z (matrixMatrixDef_110 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixMatrixDef_110 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) IsConvexMeasureExistsPred82 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixMatrixDef_110 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = matrixMatrixDef_110 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixMatrixDef_110]
  rw [hsub]
  congr 1
  funext q
  simp

theorem witt_subspace_eq_lem_442 (j : Fin n) :
    (wittSubspaceDef_758 j + fun q => wittSubspaceDef_758 j (!q.1, q.2)) = matrixDef_204 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [wittSubspaceDef_758, matrixDef_204, add_comm]

theorem witt_subspace_eq_of_matrix_lem_70 (hξ : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {w : Matrix Bool A (WittSubspaceNs46 p)}
    (hw : IsFrame w) (j : Fin n) {N N' : WittSubspaceNs46 p} (h : IsUnit (N' - N)) (s : WittSubspaceNs46 p) :
    ξ Z (matrixMatrixDef_110 1 N 1 N' w) (matrixDef_204 j) = ξ Z (matrixMatrixDef_24 s w) (matrixDef_204 j) := by
  rw [witt_subspace_eq_of_matrix_lem_102]
  calc ξ Z (matrixMatrixDef_110 1 N 1 N' w) (matrixDef_204 j) = ξ Z (matrixMatrixDef_110 1 N 0 (N' - N) w) (matrixDef_204 j) :=
        witt_subspace_eq_of_matrix_lem_64 (M := matrixMatrixDef_110 1 N 1 N' w) hξ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_6 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply]
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixMatrixDef_110 1 N 0 1 w) (matrixDef_204 j) :=
        witt_subspace_eq_of_matrix_lem_50 (M := matrixMatrixDef_110 1 N 0 1 w) hξ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_6 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixMatrixDef_110]
            · simp [matrixMatrixDef_110])
    _ = ξ Z (matrixMatrixDef_110 1 s 0 1 w) (matrixDef_204 j) :=
        witt_subspace_eq_of_matrix_lem_64 (M := matrixMatrixDef_110 1 N 0 1 w) hξ IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_6 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply]
              ring
            · simp [matrixMatrixDef_110, Matrix.updateRow_apply])

end WittSubspaceNs796

open WittSubspaceNs796 in
theorem witt_subspace_eq_lem_2534 : WittSubspaceNs796 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s IsConvexMeasureExistsPred82 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame (matrixMatrixDef_110 1 N 1 N' w) := witt_subspace_prop_of_matrix_lem_6 hw (by convert h' using 1; ring)
  rw [witt_subspace_eq_of_matrix_lem_116 hξ IsConvexMeasureExistsPred82 hw j h', witt_subspace_eq_of_matrix_lem_116 hξ IsConvexMeasureExistsPred82 hw j h, witt_subspace_eq_of_matrix_lem_14 hξ IsConvexMeasureExistsPred82 hM, ← hξ.add Z _ _ _ IsConvexMeasureExistsPred82 hM,
    witt_subspace_eq_lem_442, witt_subspace_eq_of_matrix_lem_70 hξ IsConvexMeasureExistsPred82 hw j h' s]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
