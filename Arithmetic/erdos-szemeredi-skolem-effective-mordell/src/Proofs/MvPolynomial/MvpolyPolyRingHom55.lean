module

public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open Polynomial AuxNs3019.AuxNs6255

variable {K : Type} [Field K]

private def mvpolyPolyCoeffDef_4 (P : MvPolynomial (Fin 2) ℤ) : K[X][X] :=
  ∑ μ ∈ P.support, monomial (μ 1) (monomial (μ 0) (P.coeff μ : K))

private lemma eq_of_mvpoly_lem_193 (P : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyCoeffDef_4 P = (Bivariate.equivMvPolynomial K).symm (P.map (Int.castRingHom K)) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, Bivariate.equivMvPolynomial_symm_C,
    Bivariate.equivMvPolynomial_symm_X_0, Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc,
    ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, eq_intCast]

private lemma poly_ne_zero_of_mvpoly_lem_3 [CharZero K] {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    (mvpolyPolyCoeffDef_4 P : K[X][X]) ≠ 0 := by
  rw [eq_of_mvpoly_lem_193, Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact fun h ↦ hP (MvPolynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma mvpoly_aeval_eq_lem_90 (P : MvPolynomial (Fin 2) ℤ) (x y : K) :
    (mvpolyPolyCoeffDef_4 P).evalEval x y = MvPolynomial.aeval ![x, y] P := by
  have h : (aevalAeval x y).comp (Bivariate.equivMvPolynomial K).symm.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial_symm_X_0,
      Bivariate.equivMvPolynomial_symm_X_1]
  rw [eq_of_mvpoly_lem_193, ← coe_aevalAeval_eq_evalEval, ← algebraMap_int_eq,
    ← MvPolynomial.aeval_map_algebraMap K ![x, y] P, ← h]
  rfl

private lemma poly_of_mvpoly_lem_5 {P : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hP : ∀ i, P.degreeOf i ≤ n) : auxDef_682 (mvpolyPolyCoeffDef_4 P : K[X][X]) n := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_, fun j ↦ ?_⟩
  · exact (natDegree_monomial_le _).trans ((MvPolynomial.monomial_le_degreeOf 1 hμ).trans (hP 1))
  · rw [mvpolyPolyCoeffDef_4, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans
        ((MvPolynomial.monomial_le_degreeOf 0 hμ).trans (hP 0))
    · simp

theorem aux_lem_9685 : mvpolyPolyAevalDef_16 := fun _ _ _ P _ hP aux_sym_8921 ↦
  ⟨mvpolyPolyCoeffDef_4 P, poly_ne_zero_of_mvpoly_lem_3 hP, poly_of_mvpoly_lem_5 aux_sym_8921, mvpoly_aeval_eq_lem_90 P⟩

end AuxNs3019.AuxNs4487
