module
public import Proofs.PolynomialRings.RothMvpolyPolySqrt

@[expose] public section

namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem mvpoly_poly_eq_lem_2424 : IsMvpolyPolyPrimeEqPred16 := by
  intro p _ n r F x y A
  rw [primeDef_244, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, wittDef_82]
  have h : mvpolyPolyPrimeDef_20 r F x y (mvpolyPolyDef_292 (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, core_arithmetic_eq_lem_15176⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff v.1.2) h

end Arithmetic2.Roth
