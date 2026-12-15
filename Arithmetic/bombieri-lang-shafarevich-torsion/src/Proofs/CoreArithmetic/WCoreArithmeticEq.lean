import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.CoreArithmeticNs3740InjSurjStruct

set_option autoImplicit false

namespace ProjectiveVarieties.W

theorem core_arithmetic_eq_lem_11232 : CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → MatrixLinearNs602 := by
  intro _ _ N c D K L _ _ _ _ O ξ κ I t x χ hI hom polynomial_rings_eq_lem_3548 int prop_fld_28 h_nat_deg_le_hyp_104 h_poly_hyp_46 sep
  exact CoreArithmeticNs3740.matrix_linear_prop_of_mvpoly_poly_lem_14 N c D K L O ξ κ I t _ IsLocalRing.residue_surjective x (Set.image_eq_range ξ _) χ hI hom polynomial_rings_eq_lem_3548 int prop_fld_28 h_nat_deg_le_hyp_104 h_poly_hyp_46 sep

end ProjectiveVarieties.W
