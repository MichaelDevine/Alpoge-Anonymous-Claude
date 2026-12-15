import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart4
import Proofs.WittSubspace.WittSubspaceNs66TotDegMem
import Proofs.WittSubspace.WittSubspaceNs66WittWittSubspaceEqPart2
import Proofs.PolynomialRings.WittSubspaceNs66Irred8
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceMem
import Proofs.MatrixLinear.WittSubspaceNs66MainArtinGaloisMvpoly
import Proofs.WittSubspace.WittSubspaceNs66ClassesWittSubspaceEq
import Proofs.ArtinGalois.WittSubspaceNs66DegreesArtinGaloisEq
import Proofs.WittSubspace.WittSubspaceNs66ConstructionMvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceLePart3

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

theorem core_arithmetic_prop_lem_638 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (abelian_heights_le_lem_190 : IsWittSubspaceLePred74) (core_arithmetic_prop_lem_3652 : CombinatoricsGraphNs718)
    (h_step_hyp_51262 : IsCoreArithmeticEqPred238) (wide : IsWittSubspaceEqPred780) (core_arithmetic_prop_lem_2590 : IsWittSubspaceLePred122) (computable_eq_lem_998 : PolynomialRingsNs1112)
    (nat_deg_ne_zero_of_coeff_lem : IsWittSubspaceEqPred180) (root : IsWittSubspaceEqPred502) (trace : IsWittSubspaceEqPred1424)
    (core_arithmetic_eq_lem_21702 : IsWittSubspaceEqPred996) (cover : IsWittSubspaceEqPred794) (combinatorics_graph_eq_lem_238 : IsCoreArithmeticEqPred1618)
    (abelian_heights_prop_lem_146 : MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850)) (pass : IsCardLePred122 blockSize)
    (clear : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (elim : PolynomialRingsNs1992.PolynomialRingsNs1714) (lifts : IsMvpolyPolyIdealLtPred4)
    (sizes : CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct) (a : ℕ) : CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) :=
  witt_subspace_prop_lem_432 ⟨witt_subspace_eq_of_mvpoly_poly_lem_350, abelian_heights_le_lem_190, core_arithmetic_prop_lem_3652, h_step_hyp_51262, wide, core_arithmetic_prop_lem_2590, computable_eq_lem_998, nat_deg_ne_zero_of_coeff_lem, root, trace, core_arithmetic_eq_lem_21702,
    cover, combinatorics_graph_eq_lem_238, witt_subspace_eq_lem_2424, abs_eq_lem_630, artin_galois_eq_lem_5028, witt_subspace_eq_lem_2264,
    matrix_linear_eq_lem_10036, witt_subspace_eq_lem_3146, artin_galois_eq_lem_5184, witt_subspace_eq_lem_1462, witt_subspace_eq_lem_842⟩
    abelian_heights_prop_lem_146 pass clear elim lifts sizes a

end Arithmetic2.V.WittSubspaceNs66
