import Proofs.PolynomialRings.GenusCombinatoricsGraphEq

namespace Arithmetic2.MilnorWood.Genus
open Cone PolynomialRingsNs50

def IsPolynomialRingsEqPred664 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → ConvexMeasureNs20 → IsPolynomialRingsLtPred120 System.CoreArithmeticNs134 → IsNcardExistsPred6 → IsPolynomialRingsLtPred78 →
    IsContExistsPred20 → IsLogSumExistsPred → IsPolynomialRingsLtPred120 System.NcardValStruct

def IsCoreArithmeticEqPred2678 : Prop := MatrixLinearNs110.FinPlaceInjStruct4 → IsWittSubmoduleMatrixLePred → IsPolynomialRingsLtPred120 System.CoreArithmeticNs134 → IsPolynomialRingsLtPred120 System.WittSubspaceWeightsNs4 →
    IsArtinGaloisEqPred2244 (fun s => ack 18 (s + 5)) → IsPolynomialRingsExistsPred390 → IsPolynomialRingsLePred186 ∧ IsWittSubspaceExistsPred38

theorem core_arithmetic_prop_lem_1038 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) (core_arithmetic_prop_of_finrank_compact_lem : IsContExistsPred10) (sums : MatrixLinearNs110.FinPlaceInjStruct4) (cells : ConvexMeasureNs20)
    (mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred) (val_fld_5464 : IsPolynomialRingsLtPred120 System.CoreArithmeticNs134) (core_arithmetic_prop_lem_212 : IsNcardExistsPred6) (artin_galois_prop_lem_2850 : IsPolynomialRingsLtPred78)
    (tower : IsContExistsPred20) (core_arithmetic_eq_lem_3432 : IsLogSumExistsPred) (weights : IsPolynomialRingsEqPred664) (forms : IsArtinGaloisEqPred1878)
    (height : IsArtinGaloisEqPred2244 fun s => ack 18 (s + 5)) (h_step_hyp_25238 : IsPolynomialRingsExistsPred390) (last : IsCoreArithmeticEqPred2678) :
    IsPolynomialRingsLePred186 ∧ IsWittSubspaceExistsPred38 :=
  last sums mvpolyPolyDef_1390 val_fld_5464 (fun g S Q co cell hg h => forms Q (val_fld_5464 g S Q co cell hg h)
    (weights witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_prop_of_finrank_compact_lem cells val_fld_5464 core_arithmetic_prop_lem_212 artin_galois_prop_lem_2850 tower core_arithmetic_eq_lem_3432 g S Q co cell hg h)) height h_step_hyp_25238

end Arithmetic2.MilnorWood.Genus
