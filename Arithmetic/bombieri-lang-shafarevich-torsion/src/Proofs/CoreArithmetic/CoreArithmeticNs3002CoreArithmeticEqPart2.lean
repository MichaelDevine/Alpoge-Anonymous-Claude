import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs3002OnePolynomialRingsEq
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002

theorem core_arithmetic_eq_lem_10920 (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformBounds.IsMatrixLinearExistsPred566 := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt val_iff_lem_160
  have := (val_abs_ne_zero_lem_4 k R fg (τ ⊕ κ) O u i val_iff_lem_160).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact polynomial_rings_prop_of_mvpoly_poly_lem_894 O tt val_iff_lem_160.1 val_iff_lem_160.2.1 val_iff_lem_160.2.2 s hs _ rfl

end UniformBounds.CoreArithmeticNs3002
