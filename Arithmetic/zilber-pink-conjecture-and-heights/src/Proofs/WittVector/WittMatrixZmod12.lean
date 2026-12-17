import Proofs.Matrix.MatrixZmodPrime8

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs4616

variable {p : ℕ} [Fact p.Prime]

def matrixDef_122 {A : Type} (a b c d : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) : Matrix Bool A (AuxNs265 p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem eq_of_matrix_lem_673 {A : Type} (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) :
    matrixDef_12 t w = matrixDef_122 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixDef_12, matrixDef_287, matrixDef_122]

theorem of_matrix_lem_100 {A : Type} {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) {a b c d : AuxNs265 p}
    (h : IsUnit (a * d - b * c)) : AuxNs564 (matrixDef_122 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold AuxNs564 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixDef_122, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have aux_sym_5336 := key true
  have aux_sym_5555 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at aux_sym_5336 aux_sym_5555
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * aux_sym_5555 - c.coeff 0 * aux_sym_5336
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * aux_sym_5336 - b.coeff 0 * aux_sym_5555
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}

theorem eq_of_matrix_nnreal_lem_7 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {M M' : Matrix Bool A (AuxNs265 p)}
    (hM : AuxNs564 M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : AuxNs265 p) (hαγ : α ≠ γ)
    (h_step_21305 : ∀ m, aux_sym_5807 (fun i => a (α, i)) m ≤ aux_sym_5807 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.aux_sym_4519 Z M a α γ 0 χ hαγ aux_sym_5944 hM (fun m => by simpa using h_step_21305 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem eq_of_matrix_nnreal_lem_3 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {M M' : Matrix Bool A (AuxNs265 p)}
    (hM : AuxNs564 M) (a : Bool × Fin n → ℝ≥0) (u : Bool → AuxNs265 p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u aux_sym_5944 hM hu

theorem aux_le_lem_4042 (j : Fin n) (m : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) m ≤ aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) m := by
  have hr : aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold aux_sym_5807 nnrealDef_161
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold aux_sym_5807 nnrealDef_161
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem eq_of_matrix_lem_782 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {w : Matrix Bool A (AuxNs265 p)}
    (hw : AuxNs564 w) (j : Fin n) {N N' : AuxNs265 p} (h : IsUnit (N' - N)) :
    ξ Z (matrixDef_12 N w) (nnrealDef_161 j) = ξ Z (matrixDef_122 1 N 1 N' w) (nnrealDef_161 j) := by
  set χ : AuxNs265 p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_step_3967 : IsUnit χ := h.unit⁻¹.isUnit
  rw [eq_of_matrix_lem_673]
  calc ξ Z (matrixDef_122 1 N 0 1 w) (nnrealDef_161 j) = ξ Z (matrixDef_122 1 N χ (χ * N') w) (nnrealDef_161 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by simp)) _ true false χ (by decide)
          (aux_le_lem_4042 j) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
            · simp [matrixDef_122, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixDef_122 1 N 1 N' w) (nnrealDef_161 j) :=
        eq_of_matrix_nnreal_lem_3 (M := matrixDef_122 1 N 1 N' w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_step_3967])
          (by
            funext α l
            cases α
            · simp [matrixDef_122]
            · simp [matrixDef_122]
              ring)

theorem eq_of_matrix_nnreal_lem (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {w : Matrix Bool A (AuxNs265 p)}
    {N N' : AuxNs265 p} (hM : AuxNs564 (matrixDef_122 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixDef_122 1 N' 1 N w) a = ξ Z (matrixDef_122 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixDef_122 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) aux_sym_5944 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixDef_122 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = matrixDef_122 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixDef_122]
  rw [hsub]
  congr 1
  funext q
  simp

theorem aux_eq_lem_2363 (j : Fin n) :
    (nnrealDef_161 j + fun q => nnrealDef_161 j (!q.1, q.2)) = aux_sym_2299 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [nnrealDef_161, aux_sym_2299, add_comm]

theorem eq_of_matrix_lem_482 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) {w : Matrix Bool A (AuxNs265 p)}
    (hw : AuxNs564 w) (j : Fin n) {N N' : AuxNs265 p} (h : IsUnit (N' - N)) (s : AuxNs265 p) :
    ξ Z (matrixDef_122 1 N 1 N' w) (aux_sym_2299 j) = ξ Z (matrixDef_12 s w) (aux_sym_2299 j) := by
  rw [eq_of_matrix_lem_673]
  calc ξ Z (matrixDef_122 1 N 1 N' w) (aux_sym_2299 j) = ξ Z (matrixDef_122 1 N 0 (N' - N) w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 1 N' w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
            · simp [matrixDef_122, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixDef_122 1 N 0 1 w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_3 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixDef_122]
            · simp [matrixDef_122])
    _ = ξ Z (matrixDef_122 1 s 0 1 w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
              ring
            · simp [matrixDef_122, Matrix.updateRow_apply])

end AuxNs4616

open AuxNs4616 in
theorem aux_lem_23489 : AuxNs4616 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s aux_sym_5944 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : AuxNs564 (matrixDef_122 1 N 1 N' w) := of_matrix_lem_100 hw (by convert h' using 1; ring)
  rw [eq_of_matrix_lem_782 hξ aux_sym_5944 hw j h', eq_of_matrix_lem_782 hξ aux_sym_5944 hw j h, eq_of_matrix_nnreal_lem hξ aux_sym_5944 hM, ← hξ.add Z _ _ _ aux_sym_5944 hM,
    aux_eq_lem_2363, eq_of_matrix_lem_482 hξ aux_sym_5944 hw j h' s]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
