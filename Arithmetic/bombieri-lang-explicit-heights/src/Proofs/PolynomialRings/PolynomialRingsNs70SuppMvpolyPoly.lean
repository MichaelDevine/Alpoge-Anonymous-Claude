import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem supp_prop_of_mvpoly_poly_lem_2 (ρ : ι → MvPolynomial τ F) (i : ι) :
    mvpolyPolyDef_1390 ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [mvpolyPolyDef_1390, rename_monomial]

private theorem coeff_eq_of_mvpoly_poly_lem_406 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (mvpolyPolyDef_92 ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem abelian_heights_eq_of_mvpoly_poly_lem_30 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (mvpolyPolyDef_92 ρ) z) (mvpolyPolyDef_1390 ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [supp_prop_of_mvpoly_poly_lem_2, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    coeff_eq_of_mvpoly_poly_lem_406, eval_monomial]

private theorem deriv_eq_of_mvpoly_poly_lem_112 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (mvpolyPolyDef_92 ρ) z) (pderiv (Sum.inr t) (mvpolyPolyDef_1390 ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [supp_prop_of_mvpoly_poly_lem_2, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, coeff_eq_of_mvpoly_poly_lem_406, eval_monomial]
  push_cast
  ring

theorem polynomial_rings_eq_lem_108 : MvpolyPolyDerivStruct52 := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨abelian_heights_eq_of_mvpoly_poly_lem_30 ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [deriv_eq_of_mvpoly_poly_lem_112]

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
