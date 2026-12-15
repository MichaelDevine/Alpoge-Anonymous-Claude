import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmetic656
import Proofs.ComplexAnalytic.ArtinGaloisNs2220CoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticNe
import Proofs.LinearRecurrence.ArtinGaloisNs2220DerivEqPoly
import Proofs.ComplexAnalytic.ArtinGaloisNs2220ComplexAnalyticEq
import Proofs.CoreArithmetic.ArtinGaloisNs2220Inj2
import Proofs.ArtinGalois.ArtinGaloisNs2220CoeffEq22
import Proofs.CoreArithmetic.CoreArithmeticNs1042MatrixEq46
import Proofs.CoreArithmetic.CoreArithmeticNs1042CoeffEq22
import Proofs.PolynomialRings.CoreArithmeticNs1042MvpolyPolyAbs
import Proofs.CoreArithmetic.CoreArithmeticNs1042CoreArithmeticIff
import Proofs.PolynomialRings.CoreArithmeticNs1042CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs1042PolynomialRings72
import Proofs.CoreArithmetic.CoreArithmeticNs1042MapsArtinGaloisEq

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  val_fld_1144 := CoreArithmeticNs520
  val_fld_1096 := CoreArithmeticNs2278
  val_fld_1748 := PolynomialRingsNs1414
  val_fld_2764 := CoreArithmeticNs2048
  val_fld_6748 := PolynomialRingsNs2080
  val_fld_3102 := PolynomialRingsNs1780
  core_arithmetic_prop_lem_2468 := MatrixLinearMapsNs

theorem core_arithmetic_prop_lem_2468 (val_fld_4028 : IsContExistsPred10) (cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) (val_fld_2182 : PolynomialRingsStruct124)
    (val_fld_896 : LinearRecurrenceNs140.IsAnalyticNatDegNormEventuallyPred) (core_arithmetic_eq_lem_14054 : LinearRecurrenceNs140.IsSeparableProdEventuallyPred) : IsPolynomialRingsLtPred78 := by
  have val_fld_1510 := Genus.ArtinGaloisNs2220.CoreArithmeticNs3674
  have val_fld_3282 := Genus.ArtinGaloisNs2220.ConvexMeasureNs1102
  have val_fld_2780 := Genus.ArtinGaloisNs2220.CoreArithmeticNs3220 val_fld_3282
  have val_fld_2178 := Genus.ArtinGaloisNs2220.LinearRecurrenceNs92 val_fld_896 core_arithmetic_eq_lem_14054 val_fld_3282
  have val_fld_4072 := Genus.ArtinGaloisNs2220.ComplexAnalyticNs170
  have val_fld_2966 := Genus.ArtinGaloisNs2220.CoreArithmeticNs2640 cells
  have val_fld_4426 := Genus.ArtinGaloisNs2220.ArtinGaloisNs638 cells val_fld_2178
  exact core_arithmetic_prop_lem_2590.top ⟨val_fld_4028, cells, core_arithmetic_eq_lem_4442, val_fld_2182, val_fld_1510, val_fld_3282, val_fld_2780, val_fld_4072,
    val_fld_2966, val_fld_4426⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
