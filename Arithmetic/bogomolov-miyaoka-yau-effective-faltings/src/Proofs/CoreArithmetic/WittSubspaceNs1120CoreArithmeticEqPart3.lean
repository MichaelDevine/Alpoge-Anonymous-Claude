import Proofs.ArtinGalois.GenusPolyDerivCoeff

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open PolynomialRingsNs50

def IsCoreArithmeticEqPred2248 : Prop := ConvexMeasureNs20 → PolynomialRingsNs106

def IsCoreArithmeticEqPred2098 : Prop := ConvexMeasureNs20 → PolyDerivCoeffStruct → PolynomialRingsNs106 → IsArtinGaloisLePred

def IsCoreArithmeticEqPred2002 : Prop := ConvexMeasureNs20 → PolynomialRingsStruct76

def IsPolynomialRingsEqPred548 : Prop := ConvexMeasureNs20 → ConvexMeasureNs1770

def IsCoreArithmeticEqPred954 : Prop := ConvexMeasureNs20 → IsArtinGaloisLePred → PolynomialRingsStruct76 → ConvexMeasureNs1770 → IsArtinGaloisEqPred1136

def IsCoreArithmeticEqPred1908 : Prop := MatrixLinearNs110.FinPlaceInjStruct4 → ConvexMeasureNs20 → PolynomialRingsStruct76 → ConvexMeasureNs1770 → ArtinGaloisCoreNs2 → IsFinPlaceIffPred

def IsCoreArithmeticEqPred2180 : Prop := ConvexMeasureNs20 → PolynomialRingsStruct76 → ConvexMeasureNs1770 → IsFinPlaceIffPred → IsPolynomialRingsExistsPred390

def IsCoreArithmeticEqPred1170 : Prop := CoreArithmeticNs134 → IsContExistsPred10 → IsContEqPred8

def IsCoreArithmeticEqPred2212 : Prop := ConvexMeasureNs1770 → IsContEqPred8 → IsPolynomialRingsEqPred664

structure WittSubspaceNs1034 : Prop where
  val_fld_3586 : PolyDerivCoeffStruct
  matrix_linear_dvd_of_ideal_prime_lem : IsCoreArithmeticEqPred2248
  maximal : IsCoreArithmeticEqPred2098
  val_fld_3660 : IsCoreArithmeticEqPred2002
  core_arithmetic_eq_lem_12134 : IsPolynomialRingsEqPred548
  val_fld_5464 : IsCoreArithmeticEqPred954
  discr_log_prime_le_lem : ArtinGaloisCoreNs2
  val_fld_2130 : IsCoreArithmeticEqPred1908
  val_fld_2564 : IsCoreArithmeticEqPred2180
  IsMvpolyPolyAbsIffPred : IsCoreArithmeticEqPred1170
  val_fld_6694 : IsCoreArithmeticEqPred2212
  val_fld_1476 : IsCoreArithmeticEqPred2678

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134)
    (val_fld_4028 : IsContExistsPred10)
    (h_step_hyp_34770 : MatrixLinearNs110.FinPlaceInjStruct4)
    (cells : ConvexMeasureNs20) : IsArtinGaloisEqPred696 := by
  have val_fld_3586 : PolyDerivCoeffStruct := s.val_fld_3586
  have matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106 := s.matrix_linear_dvd_of_ideal_prime_lem cells
  have maximal : IsArtinGaloisLePred := s.maximal cells val_fld_3586 matrix_linear_dvd_of_ideal_prime_lem
  have val_fld_3660 : PolynomialRingsStruct76 := s.val_fld_3660 cells
  have core_arithmetic_eq_lem_12134 : ConvexMeasureNs1770 := s.core_arithmetic_eq_lem_12134 cells
  have val_fld_5464 : IsArtinGaloisEqPred1136 := s.val_fld_5464
    cells maximal val_fld_3660 core_arithmetic_eq_lem_12134
  have discr_log_prime_le_lem : ArtinGaloisCoreNs2 := s.discr_log_prime_le_lem
  have val_fld_2130 : IsFinPlaceIffPred := s.val_fld_2130
    h_step_hyp_34770 cells val_fld_3660 core_arithmetic_eq_lem_12134 discr_log_prime_le_lem
  have val_fld_2564 : IsPolynomialRingsExistsPred390 := s.val_fld_2564
    cells val_fld_3660 core_arithmetic_eq_lem_12134 val_fld_2130
  have IsMvpolyPolyAbsIffPred : IsContEqPred8 := s.IsMvpolyPolyAbsIffPred witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028
  have val_fld_6694 : IsPolynomialRingsEqPred664 := s.val_fld_6694 core_arithmetic_eq_lem_12134 IsMvpolyPolyAbsIffPred
  have val_fld_1476 : IsCoreArithmeticEqPred2678 := s.val_fld_1476
  exact ⟨val_fld_5464, val_fld_2564, val_fld_6694, val_fld_1476⟩

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
