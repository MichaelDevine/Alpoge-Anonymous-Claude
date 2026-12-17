module
public import Proofs.MvPolynomial.MvpolyMatrixDet34
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4169

open MvPolynomial Matrix

theorem mvpoly_matrix_lem_5 {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with h_step_53407
  set aux_sym_8442 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with h_step_30459
  set h_step_27211 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with h_step_36391
  set h_step_23072 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with h_step_1204
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with h_step_3871
  have hA : aux_sym_8442 = Hc * h_step_27211 := by
    ext a l
    simp [h_step_30459, h_step_53407, h_step_3871, h_step_36391, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (aux_sym_8442.updateRow j' X).det with h_step_26664
  have h_step_36781 : cramer aux_sym_8442ᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer aux_sym_8442ᵀ X
  rw [h_step_36781, det_transpose] at key
  have hinv : h_step_23072ᵀ * h_step_27211ᵀ = 1 := by
    rw [← transpose_mul, h_step_1204, h_step_36391, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = aux_sym_8442.det • (h_step_23072ᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => h_step_23072ᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, h_step_3871, h_step_1204, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem aux_lem_29226 : mvpolyMatrixDetDef := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have h_step_18435 : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (mvpoly_matrix_lem_5 h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [h_step_18435]
  rw [aux_sym_5167.AuxStruct51.aeval_eq_of_mvpoly_lem_61 hΨ, ← map_pow]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4169
