import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs970ArtinGalois1108

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties.E

theorem polynomial_rings_eq_lem_3000 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsInjExistsPred18 → IsFinrankCoeffExistsPred4 → IsFinrankCoeffExistsPred6 := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, IsConvexMeasureExistsPred82, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, matrix_linear_eq_lem_9940⟩ := PolynomialRingsNs970.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (complexAnalyticDef_134 j G) hι (fun t ht => matrix_linear_eq_lem_9940 t (IsConvexMeasureExistsPred82 t ht)) fun i => (hG i).map j
  rw [PolynomialRingsNs970.matrix_det_ne_zero_of_lin_indep_lem_4, e1] at p1 p2
  obtain ⟨core_arithmetic_ne_zero_lem_70, γ₀, -, matrix_linear_le_lem_512⟩ := p2 γ hN linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  exact ⟨PolynomialRingsNs970.deriv_val_exists_of_mvpoly_poly_lem _ O F D (fun α => (hF α).1) hα hO, gen (complexAnalyticDef_134 j G), PolynomialRingsNs970.artin_galois_eq_of_mvpoly_poly_lem_322 o.mvpoly_poly_log_height_le_lem_8 O _ _ j e2 G F hg,
    o.val_fld_774 N _ O _ _ core_arithmetic_ne_zero_lem_70 (p1 pc), e', γ₀, matrix_linear_le_lem_512⟩

end ProjectiveVarieties.E
