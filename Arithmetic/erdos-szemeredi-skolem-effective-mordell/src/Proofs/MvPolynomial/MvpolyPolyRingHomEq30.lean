module
public import Proofs.MvPolynomial.MvpolyPolyPrime2
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem mvpoly_coeff_eq_of_poly_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f)) = (f.coeff d : ℚ) := by
  rw [mvpoly_coeff_mem_of_poly_lem, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi aux_sym_8526
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) aux_sym_8526
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem mvpoly_coeff_eq_of_poly_lem_3 (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f)) = (f.coeff 0 : ℚ) := by
  rw [mvpoly_coeff_mem_of_poly_lem, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ aux_sym_8999
    simp [zero_pow aux_sym_8999]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem eval_eq_zero_of_mvpoly_lem_9 {i : Fin 2} {v : Fin 2 → ℚ} (aux_sym_6589 : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [aux_sym_6589]

theorem coeff_ne_zero_of_poly_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (aux_sym_5488 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have aux_sym_8921 := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree aux_sym_706, hd] at aux_sym_8921
  have h1 : d = 1 := by exact_mod_cast aux_sym_8921.symm
  omega

theorem aux_lem_11503 : polyDef_144 := by
  intro d f hd aux_sym_5488 hirr
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr aux_sym_706
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_poly_lem hd aux_sym_5488 hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((of_poly_lem_233 hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f) with hG
    have aux_sym_5060 : MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyDef_24 d f) = G * X 0 * X 1 := by
      simp [mvpolyPolyDef_24, hG]
    rw [aux_sym_5060]
    have h_step_54353 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have h_step_41509 : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := eval_eq_zero_of_mvpoly_lem_9 (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, mvpoly_coeff_eq_of_poly_lem_3] at this
      exact hc0 this
    have aux_sym_4939 : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := eval_eq_zero_of_mvpoly_lem_9 (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, mvpoly_coeff_eq_of_poly_lem hd.le] at this
        exact hlead this
      · have := eval_eq_zero_of_mvpoly_lem_9 (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have h_step_51979 : Squarefree G := mvpoly_of_poly_lem_2 hd hirr
    have h_step_27875 : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(h_step_54353.irreducible.isRelPrime_iff_not_dvd.mpr h_step_41509).symm, h_step_51979, h_step_54353.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr aux_sym_4939).symm, h_step_27875, hX1.squarefree⟩
  · have h := eq_of_poly_lem_282 d f
    unfold aux_sym_9593 at h ⊢
    unfold mvpolyPolyDef_24
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end aux_sym_5167.AuxNs191
