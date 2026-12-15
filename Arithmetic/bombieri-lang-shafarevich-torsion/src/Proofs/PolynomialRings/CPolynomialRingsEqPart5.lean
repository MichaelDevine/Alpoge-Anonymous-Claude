import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs1796MvpolyPolyExists
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B

theorem polynomial_rings_eq_lem_4348 : PolynomialRingsStruct340 → AbelianHeightsNs558.IsMvpolyPolyIdealLtPred := by
  intro o N n d a b K _ _ S I a0 matrix_linear_eq_lem_4104 M g
  refine ⟨((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := CoreArithmeticNs1796.mvpoly_poly_exists_lem_76 M.cut
  obtain ⟨⟨l, matrixLinearDef_216⟩, R₀, _, _, x₀, h_step_hyp_28020, gt⟩ := CoreArithmeticNs1796.IsConvexMeasureExistsPred2 o.toCoreArithmeticNs14 o.polynomial_rings_eq_lem_3916 o.val_fld_4908 a0 matrix_linear_eq_lem_4104 h M
  have polynomial_rings_eq_lem_4404 : IsIdealPrimeSchemeEqPred G x := ⟨⟨fun z => matrixLinearDef_216 ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.val_fld_4734 N d K R₀ J G x₀ h h_step_hyp_28020).2.2.1 R x polynomial_rings_eq_lem_4404
  exact CoreArithmeticNs1796.mvpoly_poly_eq_lem_4 o.sub e gt (o.val_fld_4734 N d K R J G x h polynomial_rings_eq_lem_4404).2.1
end ProjectiveVarieties.C
