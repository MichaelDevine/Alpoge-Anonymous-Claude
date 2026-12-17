import Proofs.MvPolynomial.MvpolyPrimeLog8

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

def mvpolyPolyCoeffDef_17 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem eval_eq_of_mvpoly_lem_43 (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (mvpolyPolyCoeffDef_17 F).eval t = aux_sym_2598 F t 1 := by
  unfold mvpolyPolyCoeffDef_17 aux_sym_2598
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem eq_of_mvpoly_lem_222 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem poly_le_of_mvpoly_lem_5 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (mvpolyPolyCoeffDef_17 F).natDegree ≤ d := by
  unfold mvpolyPolyCoeffDef_17
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := eq_of_mvpoly_lem_222 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_eq_of_mvpoly_lem_23 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (mvpolyPolyCoeffDef_17 F).coeff (m 0) = F.coeff m := by
  unfold mvpolyPolyCoeffDef_17
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' aux_sym_8036
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply aux_sym_8036
      have h1 := eq_of_mvpoly_lem_222 hF hm
      have h2 := eq_of_mvpoly_lem_222 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem ne_zero_of_mvpoly_lem_14 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : mvpolyPolyCoeffDef_17 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := coeff_eq_of_mvpoly_lem_23 hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem ne_zero_of_mvpoly_lem_2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : AuxNs477 d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ aux_sym_2598 F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra aux_sym_3246
  push_neg at aux_sym_3246
  apply ne_zero_of_mvpoly_lem_14 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (mvpolyPolyCoeffDef_17 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [eval_eq_of_mvpoly_lem_43]
    have := aux_sym_3246 ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (poly_le_of_mvpoly_lem_5 hF.1)

end aux_sym_4781.AuxNs6450
