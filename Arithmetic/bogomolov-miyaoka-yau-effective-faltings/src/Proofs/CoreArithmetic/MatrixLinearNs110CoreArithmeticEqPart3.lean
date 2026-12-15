import Proofs.PolynomialRings.MatrixLinearNs110ProdSumProd

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic

def IsCoreArithmeticEqPred292 : Prop := Log2.PolynomialRingsNs2212 → IdealPrimeInjStruct
def IsCoreArithmeticEqPred862 : Prop := PolynomialRingsStruct190 → IdealPrimeStruct48
def SchemesCurvesNs148 : Prop := PolynomialRingsShiftNs → IsSumExistsPred128 → IdealPrimeInjStruct → PolynomialRingsStruct190 → IdealPrimeStruct48 → IdealPrimeStruct20 → PolynomialRingsStruct268
def IsWittSubspaceEqPred322 : Prop := IsSumExistsPred128 → PolynomialRingsStruct190 → InjStruct28 → ArtinGaloisNs760
def PolynomialRingsNs738 : Prop := IsSumExistsPred128 → WittSubspaceNs72
def IsCoreArithmeticEqPred2636 : Prop := LinearRecurrenceNs140 → IsNormExistsPred2 → IsPolynomialRingsMemPred30
def IsCoreArithmeticEqPred728 : Prop := IsNormExistsPred2 → IsPolynomialRingsMemPred30 → IsPolynomialRingsEqPred326
def IsCoreArithmeticEqPred1052 : Prop := MvpolyPolyNormStruct → IsNormExistsPred2 → IsPolynomialRingsEqPred928
def IsCoreArithmeticEqPred2844 : Prop := IsMvpolyPolyNatDegExistsPred2 → IsMvpolyPolyLinIndepLePred → IsNormExistsPred2 → IsCoeffExistsPred22
def IsCoreArithmeticEqPred266 : Prop := CoreArithmeticNs134 → IsTensorLiouvilleExistsPred → IsNormExistsPred2 → IsPolynomialRingsMemPred30 → IsPolynomialRingsEqPred326 → IsPolynomialRingsEqPred928 → IsCoeffExistsPred22 →
  PolynomialRingsStruct260
def IsCoreArithmeticEqPred1540 : Prop := WittSubspaceNs72 → MvpolyPolyClosedStruct → PolynomialRingsStruct150
def IsWittSubspaceEqPred66 : Prop := CoreArithmeticNs134 → IsAbsExistsPred272 → PolynomialRingsNs82
def IsCoreArithmeticEqPred2284 : Prop := IsMvpolyPolyConvexNeZeroPred → IsAbsExistsPred272 → MvpolyPolyClosedStruct → PolynomialRingsStruct150 → IsContCompactExistsPred → MvpolyPolyContStruct8 →
  PolynomialRingsNs82 → IsPolynomialRingsExistsPred254
def IsCoreArithmeticEqPred1994 : Prop := CoreArithmeticNs134 → IsContEqPred6 → IsPolynomialRingsExistsPred254 → IsPolynomialRingsEqPred1566 → MvpolyPolySubmoduleStruct8
def IsCoreArithmeticEqPred220 : Prop := IsSumExistsPred128 → PolynomialRingsStruct268 → ArtinGaloisNs760 → ContainsSpecialLinear → ConvexMeasureNs2250 → PolynomialRingsStruct260 → PolynomialRingsNs82 → IsPolynomialRingsExistsPred254 →
  IsPolynomialRingsEqPred1566 → MvpolyPolySubmoduleStruct8 → AbelianHeightsNs4 → Positivity → PolynomialRingsNs1216

structure Algebraic2 : Prop where
  val_fld_3556 : Log2.PolynomialRingsNs2212
  mvpoly_poly_exists_lem_94 : PolynomialRingsShiftNs
  cover : IsTensorLiouvilleExistsPred
  IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140
  bounded : MvpolyPolyNormStruct
  abelian_heights_le_lem_190 : IsMvpolyPolyNatDegExistsPred2
  artin_galois_ne_lem_98 : IsMvpolyPolyLinIndepLePred

theorem core_arithmetic_prop_lem_1066 (h : Algebraic2) (deriv_sum_eq_of_coeff_lem : IsSumExistsPred128) (model : IsCoreArithmeticEqPred292) (away : PolynomialRingsStruct190)
    (MatrixLinearNs2798 : IsCoreArithmeticEqPred862) (val_fld_6632 : IdealPrimeStruct20) (atlas : SchemesCurvesNs148) (two : InjStruct28) (glue : IsWittSubspaceEqPred322)
    (presentation : PolynomialRingsNs738) (matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear) (frame : ConvexMeasureNs2250) (points : IsNormExistsPred2) (cover : IsCoreArithmeticEqPred2636)
    (val_fld_1528 : IsCoreArithmeticEqPred728) (polynomial_rings_prop_of_finrank_lem : IsCoreArithmeticEqPred1052) (core_arithmetic_eq_lem_21702 : IsCoreArithmeticEqPred2844) (core_arithmetic_eq_lem_5708 : IsCoreArithmeticEqPred266)
    (space : MvpolyPolyClosedStruct) (inverse : IsCoreArithmeticEqPred1540) (finite : IsContCompactExistsPred) (extend : MvpolyPolyContStruct8)
    (projection : IsWittSubspaceEqPred66) (primeDef_50 : IsCoreArithmeticEqPred2284) (val_fld_4936 : IsPolynomialRingsEqPred1566) (form : IsCoreArithmeticEqPred1994)
    (forms : IsCoreArithmeticEqPred220) (connected : IsMvpolyPolyConvexNeZeroPred) (common : IsAbsExistsPred272) (comb : IsContEqPred6)
    (canonical : AbelianHeightsNs4) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) (positive : Positivity) : PolynomialRingsNs1216 :=
  have hc := cover h.IsMvpolyPolyAbsEventuallyPred points
  have hp := projection witt_subspace_eq_of_mvpoly_poly_lem_350 common
  have hd := primeDef_50 connected common space (inverse (presentation deriv_sum_eq_of_coeff_lem) space) finite extend hp
  forms deriv_sum_eq_of_coeff_lem (atlas h.mvpoly_poly_exists_lem_94 deriv_sum_eq_of_coeff_lem (model h.val_fld_3556) away (MatrixLinearNs2798 away) val_fld_6632) (glue deriv_sum_eq_of_coeff_lem away two) matrix_linear_mem_of_mvpoly_poly_lem_134 frame
    (core_arithmetic_eq_lem_5708 witt_subspace_eq_of_mvpoly_poly_lem_350 h.cover points hc (val_fld_1528 points hc) (polynomial_rings_prop_of_finrank_lem h.bounded points)
      (core_arithmetic_eq_lem_21702 h.abelian_heights_le_lem_190 h.artin_galois_ne_lem_98 points)) hp hd val_fld_4936 (form witt_subspace_eq_of_mvpoly_poly_lem_350 comb hd val_fld_4936) canonical positive

end Arithmetic2.MilnorWood.MatrixLinearNs110
