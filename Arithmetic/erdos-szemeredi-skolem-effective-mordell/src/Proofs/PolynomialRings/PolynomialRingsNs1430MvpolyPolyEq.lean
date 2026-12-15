module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPoly208
public import Proofs.ArtinGalois.PolynomialRingsNs260ArtinGaloisEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430

open MvPolynomial Matrix

theorem mvpoly_poly_eq_of_det_lem {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with h_step_hyp_60346
  set MatrixLinearNs2194 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with h_step_hyp_34548
  set h_matrix_hyp_36 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with h_cont_hyp_170
  set h_matrix_hyp_22 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with h_step_hyp_1418
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with h_ne_zero_hyp_124
  have hA : MatrixLinearNs2194 = Hc * h_matrix_hyp_36 := by
    ext a l
    simp [h_step_hyp_34548, h_step_hyp_60346, h_ne_zero_hyp_124, h_cont_hyp_170, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (MatrixLinearNs2194.updateRow j' X).det with h_eq_hyp_4600
  have h_step_hyp_41694 : cramer MatrixLinearNs2194ᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer MatrixLinearNs2194ᵀ X
  rw [h_step_hyp_41694, det_transpose] at key
  have hinv : h_matrix_hyp_22ᵀ * h_matrix_hyp_36ᵀ = 1 := by
    rw [← transpose_mul, h_step_hyp_1418, h_cont_hyp_170, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = MatrixLinearNs2194.det • (h_matrix_hyp_22ᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => h_matrix_hyp_22ᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, h_ne_zero_hyp_124, h_step_hyp_1418, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem matrix_det_sum_eq_lem_36 : IsMvpolyPolyMatrixEqPred := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have h_step_hyp_20834 : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (mvpoly_poly_eq_of_det_lem h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [h_step_hyp_20834]
  rw [Arithmetic2.PolynomialRingsNs260.artin_galois_eq_of_mvpoly_poly_lem_102 hΨ, ← map_pow]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1430
