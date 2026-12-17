import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open MvPolynomial

theorem aeval_mem_of_derivation_mvpoly_lem {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    (x : ι → B) (δ : Derivation A B B) (p : Ideal B) (h : ∀ i, δ (x i) ∈ p)
    (q : MvPolynomial ι A) : δ (aeval x q) ∈ p := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using p.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact p.add_mem (p.mul_mem_left _ (h i)) (p.mul_mem_left _ hf)

theorem mvpoly_matrix_lem_7 {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    jacobianWith_2 f (MvPolynomial.X j) =
      (-1) ^ (j : ℕ) * (Matrix.of fun i k => pderiv (j.succAbove k) (f i)).det := by
  classical
  rw [jacobianWith_2, Matrix.det_succ_row_zero, Finset.sum_eq_single j]
  · simp only [Matrix.of_apply, Fin.cons_zero, pderiv_X, Pi.single_eq_same, mul_one]
    rfl
  · intro k _ hk
    simp [pderiv_X, Ne.symm hk]
  · simp

theorem aux_lem_11600 : auxDef_3441 := by
  intro _ A B _ _ _ δ hδ p hp hb'
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨b, hb⟩ := hb'
  classical
  obtain ⟨j, hj⟩ : ∃ j, δ (P.val j) ∉ p := by
    by_contra! h
    obtain ⟨q, rfl⟩ := P.aeval_val_surjective b
    exact hb (aeval_mem_of_derivation_mvpoly_lem P.val δ p h q)
  let P' : Algebra.PreSubmersivePresentation A B (Fin (n + 1)) (Fin n) :=
    { P with map := j.succAbove, map_inj := Fin.succAbove_right_injective }
  have h_step_4656 : δ (P.val j) = (-1) ^ (j : ℕ) * P'.jacobian := by
    have h1 := hP (MvPolynomial.X j)
    rw [aeval_X] at h1
    rw [h1, mvpoly_matrix_lem_7, map_mul, P'.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply, ← Matrix.det_transpose]
    simp only [map_pow, map_neg, map_one]
    congr 3
    ext i k
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, P']
  set r := δ (P.val j) with hr
  refine ⟨r, hj, ?_⟩
  let Q := Algebra.PreSubmersivePresentation.localizationAway (Localization.Away r) r
  have hu : IsUnit (algebraMap B (Localization.Away r) r) :=
    IsLocalization.Away.algebraMap_isUnit r
  let S : Algebra.SubmersivePresentation A (Localization.Away r) (Unit ⊕ Fin (n + 1))
      (Unit ⊕ Fin n) :=
    { Q.comp P' with
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, Algebra.PreSubmersivePresentation.localizationAway_jacobian]
        refine IsUnit.mul ?_ hu
        rw [(congr_arg (algebraMap B (Localization.Away r)) h_step_4656).trans (map_mul _ _ _)] at hu
        exact isUnit_of_mul_isUnit_right hu }
  exact S.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension]; omega)

end aux_sym_5167.AuxNs2369.AuxNs409
