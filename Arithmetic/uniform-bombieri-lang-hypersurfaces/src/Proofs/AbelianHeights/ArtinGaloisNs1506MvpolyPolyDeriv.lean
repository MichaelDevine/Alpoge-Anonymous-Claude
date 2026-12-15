module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open AbcStatement MvPolynomial

variable {p : ℕ}

private lemma mvpoly_poly_deriv_eq_zero_lem_10 (Λ : PeriodPair) : polynomialRingsDef_88 Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [polynomialRingsDef_88]

private lemma deriv_eq_of_mvpoly_poly_lem_188 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (derivAbsDef Λ) (rename (mvpolyPolyMatrixDef_82 h a) P) =
      aeval ![Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a), Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a),
        Λ.g₂ / 2] P := by
  have core_arithmetic_eq_lem_15176 : derivAbsDef Λ ∘ mvpolyPolyMatrixDef_82 h a = ![Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a),
      Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, core_arithmetic_eq_lem_15176]

private lemma mvpoly_poly_mem_of_matrix_zmod_lem [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (derivAbsDef Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (mvpolyPolyDef_500 p) ℤ) =
      ∑ i, (b i : ℂ) * sumZmodDef_8 Λ (S i m) := by
  simp [sumZmodDef_8, derivAbsDef, matrixZmodZmodDef_12, mvpoly_poly_deriv_eq_zero_lem_10]

theorem abelian_heights_eq_lem_288 : IsArtinGaloisEqPred676 := by
  intro h_eq_hyp_8244 h_computable_hyp_72 p _ Λ Q N S b a k hp hQ
  rw [h_computable_hyp_72 p Λ _ _ k hp, mvpolyPolyMvpolyDef_100, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, mvpoly_poly_mem_of_matrix_zmod_lem, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, deriv_eq_of_mvpoly_poly_lem_188, deriv_eq_of_mvpoly_poly_lem_188,
      ← hQ _ _ (h_eq_hyp_8244 p Λ (m 0) hp).1, ← hQ _ _ (h_eq_hyp_8244 p Λ (m 1) hp).2]
    simp [mul_assoc]

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
