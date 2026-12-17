import Proofs.NumberField.NumberFieldMvpolyFinset15

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs279
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem sum_eq_of_mvpoly_lem_12 (ρ : ι → MvPolynomial τ F) (i : ι) :
    aux_sym_10631 ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [aux_sym_10631, rename_monomial]

private theorem coeff_eq_of_mvpoly_lem_83 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (coeffDef_3 ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem aeval_eq_of_mvpoly_lem_84 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (coeffDef_3 ρ) z) (aux_sym_10631 ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [sum_eq_of_mvpoly_lem_12, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    coeff_eq_of_mvpoly_lem_83, eval_monomial]

private theorem mvpoly_aeval_eq_lem_81 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (coeffDef_3 ρ) z) (pderiv (Sum.inr t) (aux_sym_10631 ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [sum_eq_of_mvpoly_lem_12, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, coeff_eq_of_mvpoly_lem_83, eval_monomial]
  push_cast
  ring

theorem aux_lem_650 : mvpolyAevalEvalDef_6 := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨aeval_eq_of_mvpoly_lem_84 ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [mvpoly_aeval_eq_lem_81]

end aux_sym_5167.AuxNs409.AuxNs279
