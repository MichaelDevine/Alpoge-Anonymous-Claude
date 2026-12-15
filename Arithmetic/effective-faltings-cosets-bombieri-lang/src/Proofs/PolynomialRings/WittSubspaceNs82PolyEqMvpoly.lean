import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

private lemma poly_eq_of_mvpoly_lem_98 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polyMvpolyPolyDef_2 G := by
  rw [polyMvpolyPolyDef_2, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_536 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have coreArithmeticDef_2274 : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [coreArithmeticDef_2274, rename_id_apply]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_604 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polyMvpolyPolyDef_2 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (poly_eq_of_mvpoly_lem_98 G)

private lemma coeff_eq_of_poly_lem_2 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ artin_galois_exists_lem_838 coeff_ne_zero_of_val_lem
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem polynomial_rings_eq_lem_6572 : MvpolyPolySeparableStruct := by
  intro K _ _ q G hG hsq matrix_linear_le_lem_662
  have hH := polynomial_rings_eq_of_mvpoly_poly_lem_604 hG
  have hc : (polyMvpolyPolyDef_2 G).coeff q ≠ 0 := by
    rw [← coeff_eq_of_poly_lem_2, hH]
    rw [coeffSumDef_4, ← polynomial_rings_eq_of_mvpoly_poly_lem_536 G, eval_rename] at matrix_linear_le_lem_662
    convert matrix_linear_le_lem_662 using 3
    funext i
    fin_cases i <;> simp
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    simp [coeffSumDef_4] at matrix_linear_le_lem_662
  have hle : (polyMvpolyPolyDef_2 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_ne_zero_hyp_1506).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polyMvpolyPolyDef_2] using h
  have IsPolyCoeffNatDegLePred6 : (polyMvpolyPolyDef_2 G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨IsPolyCoeffNatDegLePred6, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have core_arithmetic_eq_zero_lem_46 : polyMvpolyPolyDef_2 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← IsPolyCoeffNatDegLePred6, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have mvpoly_poly_tot_deg_le_lem_206 : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      polynomial_rings_eq_of_mvpoly_poly_lem_536]
  have hunit := (hsq _ ⟨_, mvpoly_poly_tot_deg_le_lem_206⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_536] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end Arithmetic2.WittSubspaceNs82
