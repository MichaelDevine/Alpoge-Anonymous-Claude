module

public import Proofs.Polynomial.PolyComplexProd
public import Proofs.Complex.ComplexFinsetIff
public import Proofs.Matrix.MatrixDetComplexNeZero7
public import Proofs.Matrix.MatrixEq6

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem poly_lem_125 (m : ℕ) (τ : ℍ) : (aux_sym_9751 m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem poly_card_eq_lem_4 (m : ℕ) (τ : ℍ) :
    (aux_sym_9751 m τ).natDegree = (aux_sym_6642 m).card := by
  rw [aux_sym_9751, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem aux_eq_lem_3365 (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    aux_sym_9751 m (γ • τ) = aux_sym_9751 m τ := by
  obtain ⟨e, he⟩ := aux_eq_lem_16588 m γ
  rw [aux_sym_9751, aux_sym_9751, ← Finset.prod_coe_sort (aux_sym_6642 m),
    ← Finset.prod_coe_sort (aux_sym_6642 m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, aux_sym_3420]

end aux_sym_3002
