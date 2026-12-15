import Proofs.PolynomialRings.AllDegreesFormIdealFinrankSum

noncomputable section
namespace Arithmetic2.AllDegreesForm
open MvPolynomial

private lemma mvpoly_poly_prop_lem_206 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    MatrixLinearTaylorNs2 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma mvpoly_poly_exp_prop_lem {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    MatrixLinearTaylorNs2 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1096 {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : MatrixLinearTaylorNs2 ℓ k P B) (hQ : MatrixLinearTaylorNs2 ℓ k Q B') : MatrixLinearTaylorNs2 ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma abs_prop_of_mvpoly_poly_lem {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : MatrixLinearTaylorNs2 ℓ k P B) : MatrixLinearTaylorNs2 ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_30 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : MatrixLinearTaylorNs2 ℓ k P B) : MatrixLinearTaylorNs2 ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem polynomial_rings_eq_lem_6354 : IsMvpolyPolyExpLePred := fun _ _ _ ℓ _ _ =>
  ⟨mvpoly_poly_prop_lem_206 ℓ _, mvpoly_poly_exp_prop_lem ℓ, fun _ _ hP hQ => polynomial_rings_prop_of_mvpoly_poly_lem_1096 hP hQ,
    fun _ n hP => abs_prop_of_mvpoly_poly_lem n hP, fun _ hk hB hP => polynomial_rings_prop_of_mvpoly_poly_lem_30 hk hB hP⟩

theorem polynomial_rings_eq_lem_5908 : IsMvpolyPolyExpLePred := polynomial_rings_eq_lem_6354

end Arithmetic2.AllDegreesForm
