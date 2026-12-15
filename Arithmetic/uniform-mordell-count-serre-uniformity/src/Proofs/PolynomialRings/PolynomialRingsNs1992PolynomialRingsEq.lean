import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2
import Proofs.PolynomialRings.CombinatoricsGraphNs812CoreArithmetic452
import Proofs.WittSubspace.CombinatoricsGraphNs812WittSubspaceEq

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem polynomial_rings_eq_lem_5310 : IsDetEqPred := by
  intro hc l
  have hpc : E.CoreArithmeticNs156.IsPrimeExistsPred46 (E.CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (E.CoreArithmeticNs156.coreArithmeticDef_260 l) l :=
    E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_2812 _ _ _ (E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_608 2 3 _ _ _ (E.CoreArithmeticNs156.CombinatoricsGraphNs812.coreArithmeticDef_452 2 4 E.CoreArithmeticNs156.coreArithmeticDef_2754 E.CoreArithmeticNs156.mvpoly_poly_coeff_le_lem_92
      (by norm_num [E.CoreArithmeticNs156.coreArithmeticDef_2754]) (by norm_num [E.CoreArithmeticNs156.coreArithmeticDef_2754, E.CoreArithmeticNs156.mvpoly_poly_coeff_le_lem_92]) l))
  refine hc (E.CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (E.CoreArithmeticNs156.coreArithmeticDef_260 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end Arithmetic2.PolynomialRingsNs1992
