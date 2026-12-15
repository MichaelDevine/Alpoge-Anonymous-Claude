import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.PolynomialRings.PolynomialRingsNs2220Hom
set_option autoImplicit false

theorem ProjectiveVarieties.core_arithmetic_eq_lem_1518 : ProjectiveVarieties.MatrixLinearNs724 := by
  intro N c A _ G κ j
  have r := fun f => (ProjectiveVarieties.PolynomialRingsNs2220.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (ProjectiveVarieties.PolynomialRingsNs2220.matrix_linear_prop_of_mvpoly_poly_lem_16 _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), ProjectiveVarieties.PolynomialRingsNs2220.det_deriv_eq_zero_lem G _, ProjectiveVarieties.PolynomialRingsNs2220.IsTensorLiouvilleLtPred G κ j, fun d h i => ?_,
    fun B _ ψ f => ProjectiveVarieties.PolynomialRingsNs2220.witt_subspace_eq_lem_6 G _ ψ f⟩
  have q := ProjectiveVarieties.PolynomialRingsNs2220.deriv_sum_eq_of_mvpoly_poly_lem (Fin.cons j κ) (fun l : Fin (c + 1) => (ProjectiveVarieties.PolynomialRingsNs2220.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
