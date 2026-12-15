module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

namespace PolynomialRingsNs276

theorem convex_measure_le_lem_1580 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : WittSubspaceNs424.ConvexMeasurePermNs β m G) : WittSubspaceNs424.ConvexMeasurePermNs β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end PolynomialRingsNs276

theorem abs_eq_lem_732 : PolynomialRingsNs276 := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_val_lt_hyp_10
  rcases h n σ ν B β ρ hcard hρ F hd x v hx diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_val_lt_hyp_10 with ⟨H, coeff_ne_zero_of_val_lem, hs, hz⟩ | hle
  · exact Or.inl ⟨H, coeff_ne_zero_of_val_lem, PolynomialRingsNs276.convex_measure_le_lem_1580 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
