import Proofs.PolynomialRings.PolynomialRingsNs656MvpolyPolyNe
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs656
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem log_card_sum_le_lem (MatrixLinearRingNs4 : Derivation ℂ K K) (x : Fin 2 → K) (p : MvPolynomial (Fin 2) ℂ) :
    MatrixLinearRingNs4 (aeval x p) = aeval x (pderiv 0 p) * MatrixLinearRingNs4 (x 0) + aeval x (pderiv 1 p) * MatrixLinearRingNs4 (x 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add]
    fin_cases n <;> simp <;> ring

theorem deriv_lt_lem_2 (D : ℕ) (y : ℕ × ℕ → ℂ) :
    matrix_linear_eq_of_mvpoly_poly_lem_274 D (fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) = pderiv 0 (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) := by
  ext s
  rw [coeff_nat_deg_le_lem_106, coeff_pderiv, coeff_nat_deg_le_lem_106]
  have h0 : (s + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 = s 0 + 1 := by simp
  have h1 : (s + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = s 1 := by simp
  rw [h0, h1]
  split_ifs <;> first | omega | (simp; done) | (push_cast; ring)

theorem deriv_lt_lem_12 (D : ℕ) (y : ℕ × ℕ → ℂ) :
    matrix_linear_eq_of_mvpoly_poly_lem_274 D (fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) = pderiv 1 (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) := by
  ext s
  rw [coeff_nat_deg_le_lem_106, coeff_pderiv, coeff_nat_deg_le_lem_106]
  have h0 : (s + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = s 0 := by simp
  have h1 : (s + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = s 1 + 1 := by simp
  rw [h0, h1]
  split_ifs <;> first | omega | (simp; done) | (push_cast; ring)

theorem deriv_ne_zero_of_mvpoly_poly_lem_2 (u v : K) (hu : Transcendental ℂ u) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (det_exists_lem_30 : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) : aeval ![u, v] (pderiv 1 G) ≠ 0 := by
  have hk : 1 ≤ G.degreeOf 1 := by
    by_contra hk
    have core_arithmetic_exists_lem_758 : G.degreeOf 1 = 0 := by omega
    have hd := degreeOf_rename_of_injective (Equiv.injective matrix_linear_eq_lem_2540) (p := G) 1
    rw [show matrix_linear_eq_lem_2540 1 = 0 from rfl, core_arithmetic_exists_lem_758, ← natDegree_finSuccEquiv] at hd
    have h0 := (det_exists_lem_30 G).2 dvd_rfl
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_502, polynomial_rings_eq_of_mvpoly_poly_lem_968, Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
    have hinj := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => u)).2 hu
    have hr : (finSuccEquiv ℂ 1 (rename matrix_linear_eq_lem_2540 G)).coeff 0 = 0 := by
      exact algebraicIndependent_iff_injective_aeval.1 hinj
        (show aeval (fun _ : Fin 1 => u) ((finSuccEquiv ℂ 1 (rename matrix_linear_eq_lem_2540 G)).coeff 0) =
          aeval (fun _ : Fin 1 => u) 0 from h0.trans (map_zero (aeval fun _ : Fin 1 => u)).symm)
    have hz : finSuccEquiv ℂ 1 (rename matrix_linear_eq_lem_2540 G) = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hr, map_zero]
    have : rename matrix_linear_eq_lem_2540 G = 0 := (finSuccEquiv ℂ 1).injective (by rw [hz, map_zero])
    exact hG.ne_zero (rename_injective _ (Equiv.injective matrix_linear_eq_lem_2540) (by rw [this, map_zero]))
  intro h
  have hdvd := (det_exists_lem_30 _).1 h
  obtain ⟨s, hs, hsk⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_of_ne_empty
    (fun he => hG.ne_zero (support_eq_empty.1 he))) (fun m => m 1)
  have h_step_hyp_24914 : s 1 = G.degreeOf 1 := by rw [degreeOf_eq_sup]; exact hsk.symm
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ s := by
    intro j; fin_cases j
    · simp
    · simp <;> omega
  have coeff_ne_zero_of_val_lem : pderiv 1 G ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (s - Finsupp.single 1 1)) h0
    simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    rw [show (0 : MvPolynomial (Fin 2) ℂ).coeff (s - Finsupp.single 1 1) = 0 by simp] at this
    exact (mul_ne_zero (mem_support_iff.1 hs) (Nat.cast_add_one_ne_zero _)) this
  have hlt : (pderiv 1 G).degreeOf 1 ≤ G.degreeOf 1 - 1 := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := mem_support_iff.2 (left_ne_zero_of_mul hm)
    have := monomial_le_degreeOf 1 hm'
    simp at this
    omega
  have := deg_le_of_mvpoly_poly_lem_24 hdvd coeff_ne_zero_of_val_lem 1
  omega

end Arithmetic2.EffectiveForm.PolynomialRingsNs656
