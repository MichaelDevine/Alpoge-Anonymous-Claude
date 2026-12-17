module
public import Proofs.MvPolynomial.MvpolyMatrixRingHom23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def mvpolyMatrixOptionDef (I : Option (Fin g) → aux_sym_10374 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (auxDef_912 g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvpolyDetComplexDef_6 (I : Option (Fin g) → aux_sym_10374 g M)
    (b : aux_sym_10374 g M) (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    MvPolynomial (auxDef_912 g M) ℂ :=
  rename Sum.inl B * (mvpolyMatrixOptionDef I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma eq_of_mvpoly_ring_hom_lem_20 (φ : ℂ →+* ℂ) (I : Option (Fin g) → aux_sym_10374 g M)
    (b : aux_sym_10374 g M) (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    (mvpolyDetComplexDef_6 I b A B).map φ = mvpolyDetComplexDef_6 I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (mvpolyMatrixOptionDef (M := M) I) = mvpolyMatrixOptionDef I := by
    ext s t
    cases t <;> simp [mvpolyMatrixOptionDef]
  simp only [mvpolyDetComplexDef_6, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma matrix_det_eq_of_complex_lem_6 (x : auxDef_912 g M → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    eval x (mvpolyMatrixOptionDef I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [mvpolyMatrixOptionDef]

private lemma matrix_det_of_mvpoly_lem (x : auxDef_912 g M → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M)
    (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    eval x (mvpolyDetComplexDef_6 I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [mvpolyDetComplexDef_6, eval_rename, matrix_det_eq_of_complex_lem_6]

private lemma matrix_det_eq_lem_51 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    matrixDetComplexDef_71 M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (aux_sym_3667 M τ z (I s)) fun j => matrixComplexDerivDef_23 M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (aux_sym_3667 M τ z (I s)) fun j => matrixComplexDerivDef_23 M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have aux_sym_6589 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have aux_sym_5952 : matrixDetComplexDef_71 M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [matrixDetComplexDef_71]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, matrixComplexDerivDef_23]
      field_simp
  rw [aux_sym_5952, Matrix.det_mul_row, aux_sym_6589]

private lemma matrix_det_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    (∏ s, ε (I s)) * matrixDetComplexDef_71 M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * aux_sym_3667 M τ z (σ (I s))) fun j =>
          ε (I s) * matrixComplexDerivDef_23 M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (aux_sym_3667 M τ z (σ (I s))) fun j => matrixComplexDerivDef_23 M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * aux_sym_3667 M τ z (σ (I s))) fun j =>
        ε (I s) * matrixComplexDerivDef_23 M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [matrix_det_eq_lem_51, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma eval_eq_zero_of_mvpoly_matrix_lem_4 {I : Option (Fin g) → aux_sym_10374 g M}
    {b : aux_sym_10374 g M} {A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    (h : mvpolyMatrixComplexDef_6 M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : AuxNs1421 τ)
    (z : Fin g → ℂ) : eval (matrixComplexDef_38 M τ z) (mvpolyDetComplexDef_6 I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have h_step_25136 := h τ hτ z
  rw [matrix_det_eq_lem_51] at h_step_25136
  rw [matrix_det_of_mvpoly_lem]
  apply mul_left_cancel₀ h2
  simp only [matrixComplexDef_38, Function.comp_def, Sum.elim_inl, Sum.elim_inr, matrixComplexDef_45,
    matrixComplexDef_138] at h_step_25136 ⊢
  linear_combination h_step_25136

theorem aux_lem_10010 : auxDef_1035 := by
  intro g M hM h_step_31635 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have aux_sym_6589 := h_step_31635 φ k hk hφ σ hσ (mvpolyDetComplexDef_6 I b A B)
    (eval_eq_zero_of_mvpoly_matrix_lem_4 hAB) τ' hτ' z
  rw [eq_of_mvpoly_ring_hom_lem_20, matrix_det_of_mvpoly_lem] at aux_sym_6589
  rw [matrix_det_lem_8]
  simp only [matrixComplexDef_153, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    matrixComplexDef_12] at aux_sym_6589 ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * aux_sym_6589
private lemma eq_zero_of_mvpoly_matrix_lem_7 {g M : ℕ} (hM : 0 < M) (aux_sym_4200 : mvpolyMatrixComplexDef_18 g M)
    (h_step_6662 : matrixDef_301 g M) (huniq : matrixComplexNormDef_13 g)
    (Q : MvPolynomial (auxDef_912 g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z, eval (matrixComplexDef_38 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : mvpolyMatrixComplexDef_41 Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun aux_sym_3574 => mvpolyMatrixComplexDef_41 Q aux_sym_3574.1 aux_sym_3574.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro aux_sym_3574 hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (h_step_6662 hM m aux_sym_3574.1 aux_sym_3574.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := aux_sym_4200 hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem aux_lem_24605 : auxDef_8278 := by
  intro g M hM aux_sym_4200 h_step_6662 huniq h_step_50472 φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := h_step_50472 φ k hk hφ σ hσ Q τ' z hτ'
  simp only [eq_zero_of_mvpoly_matrix_lem_7 hM aux_sym_4200 h_step_6662 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end aux_sym_5167.aux_sym_6953
