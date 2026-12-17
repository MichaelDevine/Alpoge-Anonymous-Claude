module
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Polynomial.PolyIdealAlgHomLe
public import Proofs.MvPolynomial.MvpolyIdealComplexLe

@[expose] public section

namespace AuxNs3019

theorem aux_lem_1193 : polyIdealAlgHomDef_3 := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.poly_coeff_le_of_ideal_lem I hN hf hc he

theorem aux_lem_33229 : polyIdealAlgHomDef := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.poly_finset_le_of_ideal_lem I hN hF hc he k

theorem aux_lem_25532 : mvpolyIdealAlgHomDef_6 := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.mvpoly_coeff_le_of_ideal_lem I hN hτ hσ hc he

end AuxNs3019
