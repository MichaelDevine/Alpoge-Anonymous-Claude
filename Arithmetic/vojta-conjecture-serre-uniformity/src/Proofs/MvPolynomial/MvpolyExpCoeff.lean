import Proofs.NumberField.NumberFieldMvpolyTrace

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open MvPolynomial

private lemma mvpoly_lem_164 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    AuxNs3545 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma mvpoly_exp_lem {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    AuxNs3545 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma of_mvpoly_lem_448 {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : AuxNs3545 ℓ k P B) (hQ : AuxNs3545 ℓ k Q B') : AuxNs3545 ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma of_mvpoly_lem_373 {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : AuxNs3545 ℓ k P B) : AuxNs3545 ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma of_mvpoly_lem_10 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : AuxNs3545 ℓ k P B) : AuxNs3545 ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem aux_lem_28370 : mvpolyExpDef := fun _ _ _ ℓ _ _ =>
  ⟨mvpoly_lem_164 ℓ _, mvpoly_exp_lem ℓ, fun _ _ hP hQ => of_mvpoly_lem_448 hP hQ,
    fun _ n hP => of_mvpoly_lem_373 n hP, fun _ hk hB hP => of_mvpoly_lem_10 hk hB hP⟩

theorem aux_lem_26412 : mvpolyExpDef := aux_lem_28370

end aux_sym_5167.aux_sym_10058
