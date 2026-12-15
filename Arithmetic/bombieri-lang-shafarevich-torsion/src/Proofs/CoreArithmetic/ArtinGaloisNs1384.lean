import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.PolynomialRings.PolynomialRingsNs2008MatrixLinearExists
import Proofs.MatrixLinear.CoreArithmeticNs2384Den

set_option autoImplicit false

theorem ProjectiveVarieties.W.ArtinGaloisNs1384 : ProjectiveVarieties.CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → ProjectiveVarieties.IsPolynomialRingsIffPred42 → ProjectiveVarieties.W.Order → ProjectiveVarieties.W.AbelianHeightsNs20 := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h matrix_linear_le_lem_2338 e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact CoreArithmeticNs2384.matrix_linear_prop_of_matrix_lem o.sat o.gen o.cramer o.val_fld_4662 o.closure O m (PolynomialRingsNs2008.prod_eq_lem_460 o.sat m) rfl ir p f p' r G h matrix_linear_le_lem_2338 e
