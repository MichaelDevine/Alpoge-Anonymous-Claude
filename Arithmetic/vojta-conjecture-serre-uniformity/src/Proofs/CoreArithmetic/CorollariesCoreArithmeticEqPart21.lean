module
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.CombinatoricsGraph.ModularFormPolyCoeffLe
public import Proofs.CombinatoricsGraph.ModularFormMvpolyPolyLe

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_788 : PolyIdealHasSumStruct2 := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.poly_coeff_le_of_ideal_lem_2 I hN hf hc he

theorem core_arithmetic_eq_lem_25612 : PolyIdealHasSumStruct := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.poly_coeff_le_of_ideal_lem I hN hF hc he k

theorem core_arithmetic_eq_lem_19700 : MvpolyPolyIdealStruct30 := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.mvpoly_poly_le_of_ideal_lem_2 I hN hτ hσ hc he

end Corollaries
