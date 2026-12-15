module

public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Corollaries.Curves

variable {K : Type} [Field K]

private def mvpolyPolySuppDef_16 (P : MvPolynomial (Fin 2) ℤ) : K[X][X] :=
  ∑ μ ∈ P.support, monomial (μ 1) (monomial (μ 0) (P.coeff μ : K))

private lemma mvpoly_poly_eq_lem_1654 (P : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolySuppDef_16 P = (Bivariate.equivMvPolynomial K).symm (P.map (Int.castRingHom K)) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, Bivariate.equivMvPolynomial_symm_C,
    Bivariate.equivMvPolynomial_symm_X_0, Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc,
    ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, eq_intCast]

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_122 [CharZero K] {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    (mvpolyPolySuppDef_16 P : K[X][X]) ≠ 0 := by
  rw [mvpoly_poly_eq_lem_1654, Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact fun h ↦ hP (MvPolynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma mvpoly_poly_eq_lem_1604 (P : MvPolynomial (Fin 2) ℤ) (x y : K) :
    (mvpolyPolySuppDef_16 P).evalEval x y = MvPolynomial.aeval ![x, y] P := by
  have h : (aevalAeval x y).comp (Bivariate.equivMvPolynomial K).symm.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial_symm_X_0,
      Bivariate.equivMvPolynomial_symm_X_1]
  rw [mvpoly_poly_eq_lem_1654, ← coe_aevalAeval_eq_evalEval, ← algebraMap_int_eq,
    ← MvPolynomial.aeval_map_algebraMap K ![x, y] P, ← h]
  rfl

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_432 {P : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hP : ∀ i, P.degreeOf i ≤ n) : DegreeLe (mvpolyPolySuppDef_16 P : K[X][X]) n := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_, fun j ↦ ?_⟩
  · exact (natDegree_monomial_le _).trans ((MvPolynomial.monomial_le_degreeOf 1 hμ).trans (hP 1))
  · rw [mvpolyPolySuppDef_16, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans
        ((MvPolynomial.monomial_le_degreeOf 0 hμ).trans (hP 0))
    · simp

theorem polynomial_rings_eq_lem_2134 : MvpolyPolyDegStruct6 := fun _ _ _ P _ hP IsPolyCoeffNatDegLePred6 ↦
  ⟨mvpolyPolySuppDef_16 P, polynomial_rings_ne_zero_of_mvpoly_poly_lem_122 hP, polynomial_rings_prop_of_mvpoly_poly_lem_432 IsPolyCoeffNatDegLePred6, mvpoly_poly_eq_lem_1604 P⟩

end Corollaries.AbelianHeightsNs378
