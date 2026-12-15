import Proofs.WittSubspace.CoreArithmeticNs2162ArtinGaloisNs20
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48
import Proofs.CoreArithmetic.PolynomialRingsNs50CoreArithmetic2590
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmetic656
import Proofs.ComplexAnalytic.ArtinGaloisNs2220CoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticNe
import Proofs.LinearRecurrence.ArtinGaloisNs2220DerivEqPoly
import Proofs.ComplexAnalytic.ArtinGaloisNs2220ComplexAnalyticEq
import Proofs.CoreArithmetic.ArtinGaloisNs2220Inj2
import Proofs.ArtinGalois.ArtinGaloisNs2220CoeffEq22
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmetic2590
import Proofs.CoreArithmetic.ConeCoreArithmeticEqPart4

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Genus.ArtinGaloisNs2220 Genus.PolynomialRingsNs50

theorem core_arithmetic_prop_lem_3412 (r : IsArtinGaloisEqPred696) (core_arithmetic_prop_of_finrank_compact_lem : CoreArithmeticNs1042.WittSubspaceNs1034) (tower : CoreArithmeticStruct500 → IsContExistsPred20)
    (size : CoreArithmeticStruct500 → IsLogSumExistsPred) : IsPolynomialRingsLePred114 := by
  obtain ⟨point, -, matrix_linear_mem_of_val_lem_10, -, mvpolyPolyDef_1390, val_fld_5464, height, weights, last, -⟩ := r
  exact polynomial_rings_prop_lem_1112 mvpolyPolyDef_1390 val_fld_5464 Cone.core_arithmetic_eq_lem_15130 (core_arithmetic_prop_of_finrank_compact_lem.top ⟨(WittSubspaceNs138.core_arithmetic_prop_lem_22 witt_subspace_eq_of_mvpoly_poly_lem_350).abs_ne_zero_of_mvpoly_poly_lem_22, card_le_lem_4, point, matrix_linear_mem_of_val_lem_10,
    CoreArithmeticNs3674, ConvexMeasureNs1102, CoreArithmeticNs3220 ConvexMeasureNs1102, ComplexAnalyticNs170, CoreArithmeticNs2640 card_le_lem_4,
    ArtinGaloisNs638 card_le_lem_4 (LinearRecurrenceNs92 LinearRecurrenceNs140.core_arithmetic_prop_lem_2590.val_fld_896 LinearRecurrenceNs140.core_arithmetic_eq_lem_14054 ConvexMeasureNs1102)⟩) (tower point)
    (size point) weights Cone.core_arithmetic_eq_lem_25702 height last

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
