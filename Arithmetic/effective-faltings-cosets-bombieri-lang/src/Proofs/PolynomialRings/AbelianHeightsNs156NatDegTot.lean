module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial CombinatoricsGraphPointsNs WittSubspaceNs82

variable {F : Type} [Field F]

private theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_14 (P : MvPolynomial (Fin 2) F) :
    (polynomial_rings_eq_of_mvpoly_poly_lem_1040 P).natDegree ≤ P.totalDegree := by
  rw [poly_supp_mem_of_mvpoly_lem_6]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem coeff_exists_of_mvpoly_poly_lem_16 {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (polynomial_rings_eq_of_mvpoly_poly_lem_1040 P).coeff k = 0 ∨ ∃ m, (polynomial_rings_eq_of_mvpoly_poly_lem_1040 P).coeff k = P.coeff m := by
  rw [poly_supp_mem_of_mvpoly_lem_6, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' coeff_ne_zero_of_val_lem => ite_eq_right fun h0 => coeff_ne_zero_of_val_lem ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem abs_eq_lem_420 : IsMvpolyPolyEqPred74 := by
  intro g n F _ _ P hP hB
  refine ⟨(nat_deg_tot_deg_le_of_mvpoly_poly_lem_14 P).trans hB.1, fun k => ?_⟩
  rcases coeff_exists_of_mvpoly_poly_lem_16 hP k with h | ⟨m, h⟩
  · rw [h, mvpoly_poly_sum_ne_zero_lem_2]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end Corollaries.AbelianHeightsNs156
