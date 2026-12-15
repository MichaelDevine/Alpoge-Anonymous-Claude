import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.CoreArithmeticNs3954MatrixExists224
set_option autoImplicit false

namespace ProjectiveVarieties.D
theorem core_arithmetic_eq_lem_6208 : CoreArithmeticStruct100 → IsMvpolyPolyEqZeroPred36 → IsMvpolyPolyIffPred40 := by
  intro o mvpoly_poly_det_exists_lem_2 N c d q
  obtain ⟨t, ψ, a, e, h⟩ := CoreArithmeticNs3954.polynomial_rings_eq_of_mvpoly_poly_lem_238 o.subst o.smooth o.move o.val_fld_3558 N c d q (mvpolyPolyDef_294 N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, mvpoly_poly_det_exists_lem_2 N q, fun K _ _ O y w g γ m => ?_⟩, fun j => CoreArithmeticNs3954.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := CoreArithmeticNs3954.matrix_exists_lem_224 O w m.1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs3954.matrix_exists_lem_224 O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu core_arithmetic_eq_lem_15176 ((((h K).2 y).2.1 O).1 g))
end ProjectiveVarieties.D
