import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148 MvPolynomial

theorem polynomial_rings_eq_lem_4254 : IsPrimeEqPred20 := by
  intro p _ ι _ dep c K _ y hc
  rw [wittProdDef, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [witt_eq_lem_118, constantCoeff_X, witt_subspace_lt_of_witt_lem hc]

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
