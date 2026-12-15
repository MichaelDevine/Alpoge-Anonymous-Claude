import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart4
import Proofs.WittSubspace.WittSubspaceNs138TotDegMem
import Proofs.WittSubspace.WittSubspaceNs138WittWittSubspaceEq
import Proofs.PolynomialRings.WittSubspaceNs138Irred8
import Proofs.WittSubspace.WittSubspaceNs138WittSubspaceMem
import Proofs.MatrixLinear.WittSubspaceNs138MainArtinGaloisMvpoly
import Proofs.WittSubspace.WittSubspaceNs138ShiftSumLe1490
import Proofs.ArtinGalois.WittSubspaceNs138DegreesArtinGaloisEq
import Proofs.WittSubspace.WittSubspaceNs138ConstructionMvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs138WittSubspaceLePart2

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_638 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (abelian_heights_le_lem_190 : IsWittSubspaceLePred74)
    (core_arithmetic_prop_lem_3652 : CombinatoricsGraphNs718)
    (h_step_hyp_51262 : IsCoreArithmeticEqPred238) (wide : IsWittSubspaceEqPred780) (core_arithmetic_prop_lem_2590 : IsWittSubspaceLePred122)
    (computable_eq_lem_998 : PolynomialRingsNs1112)
    (nat_deg_ne_zero_of_coeff_lem : IsWittSubspaceEqPred180) (root : IsWittSubspaceEqPred502) (trace : IsWittSubspaceEqPred1424)
    (core_arithmetic_eq_lem_21702 : IsWittSubspaceEqPred996) (cover : IsWittSubspaceEqPred794) (combinatorics_graph_eq_lem_238 : IsCoreArithmeticEqPred1618)
    (abelian_heights_prop_lem_146 : Arithmetic2.MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (EffectiveAbcEngine.coreArithmeticDef_2280
        EffectiveAbcEngine.coreArithmeticDef_850))
    (pass : IsCardLePred122 MatrixLinearNs2016.wittSubspaceDef_782)
    (clear : WittSubspaceWeightsNs12.IsWittPrimeCoeffExistsPred6) (elim : PolynomialRingsNs1992.PolynomialRingsNs1714) (lifts :
        WittSubspaceNs86.IsMvpolyPolyIdealLtPred4)
    (a : ℕ) : CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) :=
  witt_subspace_prop_lem_432 ⟨witt_subspace_eq_of_mvpoly_poly_lem_350, abelian_heights_le_lem_190, core_arithmetic_prop_lem_3652, h_step_hyp_51262, wide, core_arithmetic_prop_lem_2590, computable_eq_lem_998, nat_deg_ne_zero_of_coeff_lem, root,
    trace, core_arithmetic_eq_lem_21702, cover, combinatorics_graph_eq_lem_238, witt_subspace_eq_lem_2424, abs_eq_lem_630,
    artin_galois_eq_lem_5028, witt_subspace_eq_lem_2264, matrix_linear_eq_lem_10036, witt_subspace_eq_lem_3146,
    artin_galois_eq_lem_5184, witt_subspace_eq_lem_1462, witt_subspace_eq_lem_842⟩
    abelian_heights_prop_lem_146 pass clear elim lifts a

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
