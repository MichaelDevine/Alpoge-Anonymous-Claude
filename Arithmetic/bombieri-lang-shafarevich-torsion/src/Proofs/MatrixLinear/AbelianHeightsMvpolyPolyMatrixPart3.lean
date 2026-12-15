module
public import Proofs.PolynomialRings.AbelianHeightsMatrixStruct6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mvpolyPolyMatrixDef_42 (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (MatrixStruct6 g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvpolyPolyMvpolyDef_428 (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (b : CoreArithmeticNs3768 g M) (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    MvPolynomial (MatrixStruct6 g M) ℂ :=
  rename Sum.inl B * (mvpolyPolyMatrixDef_42 I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma matrix_linear_eq_of_mvpoly_poly_lem_148 (φ : ℂ →+* ℂ) (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (b : CoreArithmeticNs3768 g M) (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    (mvpolyPolyMvpolyDef_428 I b A B).map φ = mvpolyPolyMvpolyDef_428 I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (mvpolyPolyMatrixDef_42 (M := M) I) = mvpolyPolyMatrixDef_42 I := by
    ext s t
    cases t <;> simp [mvpolyPolyMatrixDef_42]
  simp only [mvpolyPolyMvpolyDef_428, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma matrix_det_eq_lem_336 (x : MatrixStruct6 g M → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    eval x (mvpolyPolyMatrixDef_42 I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [mvpolyPolyMatrixDef_42]

private lemma matrix_det_eq_of_mvpoly_poly_lem_6 (x : MatrixStruct6 g M → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M)
    (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    eval x (mvpolyPolyMvpolyDef_428 I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [mvpolyPolyMvpolyDef_428, eval_rename, matrix_det_eq_lem_336]

private lemma matrix_det_eq_lem_130 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    matrixDef_878 M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (matrixDef_362 M τ z (I s)) fun j => matrixDef_652 M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (matrixDef_362 M τ z (I s)) fun j => matrixDef_652 M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have core_arithmetic_eq_lem_15176 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have matrix_eq_zero_lem_168 : matrixDef_878 M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [matrixDef_878]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, matrixDef_652]
      field_simp
  rw [matrix_eq_zero_lem_168, Matrix.det_mul_row, core_arithmetic_eq_lem_15176]

private lemma matrix_det_prod_eq_lem_18 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    (∏ s, ε (I s)) * matrixDef_878 M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * matrixDef_362 M τ z (σ (I s))) fun j =>
          ε (I s) * matrixDef_652 M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (matrixDef_362 M τ z (σ (I s))) fun j => matrixDef_652 M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * matrixDef_362 M τ z (σ (I s))) fun j =>
        ε (I s) * matrixDef_652 M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [matrix_det_eq_lem_130, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_58 {I : Option (Fin g) → CoreArithmeticNs3768 g M}
    {b : CoreArithmeticNs3768 g M} {A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    (h : IsMvpolyPolyPropPred54 M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (z : Fin g → ℂ) : eval (matrixDef_202 M τ z) (mvpolyPolyMvpolyDef_428 I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have h_eq_hyp_4402 := h τ hτ z
  rw [matrix_det_eq_lem_130] at h_eq_hyp_4402
  rw [matrix_det_eq_of_mvpoly_poly_lem_6]
  apply mul_left_cancel₀ h2
  simp only [matrixDef_202, Function.comp_def, Sum.elim_inl, Sum.elim_inr, matrixDef_232,
    matrixDef_668] at h_eq_hyp_4402 ⊢
  linear_combination h_eq_hyp_4402

theorem matrix_linear_eq_lem_4230 : IsPolynomialRingsLtPred12 := by
  intro g M hM h_eq_hyp_5496 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have core_arithmetic_eq_lem_15176 := h_eq_hyp_5496 φ k hk hφ σ hσ (mvpolyPolyMvpolyDef_428 I b A B)
    (matrix_linear_eq_zero_of_mvpoly_poly_lem_58 hAB) τ' hτ' z
  rw [matrix_linear_eq_of_mvpoly_poly_lem_148, matrix_det_eq_of_mvpoly_poly_lem_6] at core_arithmetic_eq_lem_15176
  rw [matrix_det_prod_eq_lem_18]
  simp only [matrixDef_706, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    matrixDef_64] at core_arithmetic_eq_lem_15176 ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * core_arithmetic_eq_lem_15176
private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_106 {g M : ℕ} (hM : 0 < M) (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred6 g M)
    (h_step_hyp_7594 : IsMatrixNeZeroPred14 g M) (huniq : IsMatrixHasSumNormNeZeroPred g)
    (Q : MvPolynomial (MatrixStruct6 g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z, eval (matrixDef_202 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : mvpolyPolyDef_1172 Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun MatrixLinearOneNs2 => mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro MatrixLinearOneNs2 hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (h_step_hyp_7594 hM m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := matrix_linear_eq_lem_5150 hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem matrix_linear_eq_lem_10430 : IsPolynomialRingsLtPred106 := by
  intro g M hM matrix_linear_eq_lem_5150 h_step_hyp_7594 huniq h_step_hyp_57022 φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := h_step_hyp_57022 φ k hk hφ σ hσ Q τ' z hτ'
  simp only [matrix_linear_eq_zero_of_mvpoly_poly_lem_106 hM matrix_linear_eq_lem_5150 h_step_hyp_7594 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end Arithmetic2.AbelianHeights
