module
public import Proofs.PolynomialRings.RothMvpolyPolyPoly
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace Arithmetic2.Roth
open MvPolynomial

theorem mvpoly_poly_eq_of_nat_deg_lem_2 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f)) = (f.coeff d : ℚ) := by
  rw [mvpoly_poly_supp_mem_lem_60, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi coreArithmeticDef_2274
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) coreArithmeticDef_2274
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem mvpoly_poly_coeff_eq_lem_66 (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f)) = (f.coeff 0 : ℚ) := by
  rw [mvpoly_poly_supp_mem_lem_60, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ matrix_linear_eq_zero_lem_1390
    simp [zero_pow matrix_linear_eq_zero_lem_1390]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_192 {i : Fin 2} {v : Fin 2 → ℚ} (core_arithmetic_eq_lem_15176 : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [core_arithmetic_eq_lem_15176]

theorem coeff_ne_zero_of_poly_irred_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (has_deriv_eq_lem_62 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have IsPolyCoeffNatDegLePred6 := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree core_arithmetic_eq_zero_lem_46, hd] at IsPolyCoeffNatDegLePred6
  have h1 : d = 1 := by exact_mod_cast IsPolyCoeffNatDegLePred6.symm
  omega

theorem polynomial_rings_ne_zero_lem_180 : IsPolyIrredNatDegLePred := by
  intro d f hd has_deriv_eq_lem_62 hirr
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_poly_irred_lem hd has_deriv_eq_lem_62 hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((polynomial_rings_prop_of_poly_nat_deg_lem hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f) with hG
    have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyPolyDef_4 d f) = G * X 0 * X 1 := by
      simp [mvpolyPolyPolyDef_4, hG]
    rw [mvpoly_poly_coeff_eq_lem_106]
    have h_step_hyp_61424 : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have h_ne_zero_hyp_1506 : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_192 (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, mvpoly_poly_coeff_eq_lem_66] at this
      exact hc0 this
    have val_fld_2938 : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_192 (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, mvpoly_poly_eq_of_nat_deg_lem_2 hd.le] at this
        exact hlead this
      · have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_192 (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have h_eq_hyp_9090 : Squarefree G := mvpoly_poly_prop_of_irred_lem hd hirr
    have h_le_hyp_7788 : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(h_step_hyp_61424.irreducible.isRelPrime_iff_not_dvd.mpr h_ne_zero_hyp_1506).symm, h_eq_hyp_9090, h_step_hyp_61424.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr val_fld_2938).symm, h_le_hyp_7788, hX1.squarefree⟩
  · have h := supp_mem_of_poly_lem_2 d f
    unfold PolynomialRingsNs2010 at h ⊢
    unfold mvpolyPolyPolyDef_4
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end Arithmetic2.Roth
