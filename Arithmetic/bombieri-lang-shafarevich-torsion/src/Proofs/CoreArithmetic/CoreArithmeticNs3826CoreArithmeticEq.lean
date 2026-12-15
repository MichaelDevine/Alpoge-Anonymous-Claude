import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.PolynomialRings.CoreArithmeticNs3826DerivExistsMvpoly
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3826

theorem core_arithmetic_eq_lem_22818 : UniformPoints2.IsMvpolyPolyCoeffIffPred4 := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := mvpoly_poly_coeff_iff_lem_24 fg h F (UniformPoints2.val_iff_lem_8 k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end UniformPoints2.CoreArithmeticNs3826
