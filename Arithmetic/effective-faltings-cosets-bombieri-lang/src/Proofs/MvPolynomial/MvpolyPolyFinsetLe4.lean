module

public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open MvPolynomial AuxNs5658 AuxNs477

variable {F : Type} [Field F]

private theorem mvpoly_poly_le_lem_24 (P : MvPolynomial (Fin 2) F) :
    (aux_sym_8476 P).natDegree ≤ P.totalDegree := by
  rw [poly_coeff_mem_of_mvpoly_lem_2]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem aux_sym_5749 {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (aux_sym_8476 P).coeff k = 0 ∨ ∃ m, (aux_sym_8476 P).coeff k = P.coeff m := by
  rw [poly_coeff_mem_of_mvpoly_lem_2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' aux_sym_8036 => ite_eq_right fun h0 => aux_sym_8036 ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem aux_lem_8625 : numberFieldMvpolyDef_8 := by
  intro g n F _ _ P hP hB
  refine ⟨(mvpoly_poly_le_lem_24 P).trans hB.1, fun k => ?_⟩
  rcases aux_sym_5749 hP k with h | ⟨m, h⟩
  · rw [h, aux_sym_2091]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end AuxNs3019.AuxNs1893
