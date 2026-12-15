import Proofs.PolynomialRings.RothPolynomialRings1134Part2

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

def mvpolyPolySuppDef_54 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_914 (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (mvpolyPolySuppDef_54 F).eval t = polynomial_rings_eq_of_mvpoly_poly_lem_288 F t 1 := by
  unfold mvpolyPolySuppDef_54 polynomial_rings_eq_of_mvpoly_poly_lem_288
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1010 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem nat_deg_le_of_mvpoly_poly_lem_6 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (mvpolyPolySuppDef_54 F).natDegree ≤ d := by
  unfold mvpolyPolySuppDef_54
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := polynomial_rings_eq_of_mvpoly_poly_lem_1010 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_eq_of_mvpoly_poly_lem_114 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (mvpolyPolySuppDef_54 F).coeff (m 0) = F.coeff m := by
  unfold mvpolyPolySuppDef_54
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' coeff_ne_zero_of_val_lem
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply coeff_ne_zero_of_val_lem
      have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_1010 hF hm
      have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_1010 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_34 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : mvpolyPolySuppDef_54 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := coeff_eq_of_mvpoly_poly_lem_114 hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_6 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : WittSubspaceNs82 d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra core_arithmetic_eq_lem_7230
  push_neg at core_arithmetic_eq_lem_7230
  apply polynomial_rings_ne_zero_of_mvpoly_poly_lem_34 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (mvpolyPolySuppDef_54 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_914]
    have := core_arithmetic_eq_lem_7230 ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (nat_deg_le_of_mvpoly_poly_lem_6 hF.1)

end ExplicitBounds.RothTheorem
