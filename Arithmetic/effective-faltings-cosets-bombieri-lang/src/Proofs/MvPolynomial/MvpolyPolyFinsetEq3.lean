import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial

private lemma poly_aeval_eq_of_mvpoly_lem_15 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = mvpolyPolyAevalDef_5 G := by
  rw [mvpolyPolyAevalDef_5, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma eq_of_mvpoly_lem_118 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have aux_sym_8526 : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [aux_sym_8526, rename_id_apply]

private lemma eq_of_mvpoly_lem_136 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (mvpolyPolyAevalDef_5 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (poly_aeval_eq_of_mvpoly_lem_15 G)

private lemma coeff_eval_eq_of_poly_lem_3 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ aux_sym_8910 aux_sym_8036
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem aux_lem_29395 : mvpolyPolyDef_28 := by
  intro K _ _ q G hG hsq aux_sym_3145
  have hH := eq_of_mvpoly_lem_136 hG
  have hc : (mvpolyPolyAevalDef_5 G).coeff q ≠ 0 := by
    rw [← coeff_eval_eq_of_poly_lem_3, hH]
    rw [auxDef_426, ← eq_of_mvpoly_lem_118 G, eval_rename] at aux_sym_3145
    convert aux_sym_3145 using 3
    funext i
    fin_cases i <;> simp
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    simp [auxDef_426] at aux_sym_3145
  have hle : (mvpolyPolyAevalDef_5 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_step_41509).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [mvpolyPolyAevalDef_5] using h
  have aux_sym_8921 : (mvpolyPolyAevalDef_5 G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨aux_sym_8921, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have aux_sym_706 : mvpolyPolyAevalDef_5 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← aux_sym_8921, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have aux_sym_8200 : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      eq_of_mvpoly_lem_118]
  have hunit := (hsq _ ⟨_, aux_sym_8200⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [eq_of_mvpoly_lem_118] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end aux_sym_5167.AuxNs477
