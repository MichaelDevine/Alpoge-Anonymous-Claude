import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero
import Proofs.WittSubspace.WittSubspaceNs586CombinatoricsGraph34Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

theorem witt_coeff_eq_lem_98 : IsPrimeEqZeroPred18 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [witt_eq_lem_92, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_subspace_eq_of_witt_coeff_lem_6 (fun k hk => ?_) x
  rw [WittVector.map_coeff, coeff_eq_lem_176 hp l i hk, RingHom.coe_coe, map_pow, ideal_eq_lem_354, wittWittDef_2,
    witt_prop_lem_36 hp]
  rfl

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
