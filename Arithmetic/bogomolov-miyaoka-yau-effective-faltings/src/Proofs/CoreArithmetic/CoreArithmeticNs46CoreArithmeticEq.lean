import Proofs.PolynomialRings.GenusAbelianHeightsNs314

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open PolynomialRingsNs50

def IsCoreArithmeticEqPred2054 : Prop := IsLogExpLePred10 → WittMvpolyPolyStruct18

def IsCoreArithmeticEqPred150 : Prop := IsLogExpLePred10 → MvpolyPolyCoeffStruct50

def IsCoreArithmeticEqPred768 : Prop := WittSubspaceNs56 → IsLogExpLePred10 → WittMvpolyPolyStruct18 → MvpolyPolyCoeffStruct50 → CoreArithmeticNs1008

def PolynomialRingsNs336 : Prop := CoreArithmeticNs140 → CoreArithmeticNs3956

def IsCoreArithmeticEqPred2806 : Prop := WittSubspaceNs56 → CoreArithmeticNs1008 → IsMvpolyPolySurjExistsPred

def IsCoreArithmeticEqPred24 : Prop := WittSubspaceNs56 → IsLogExpLePred10 → PolynomialRingsStruct398

def IsCoreArithmeticEqPred904 : Prop := WittSubspaceNs56 → IsLogExpLePred10 → PolynomialRingsStruct420

def IsCoreArithmeticEqPred1048 : Prop := ConvexMeasureNs20 → WittMvpolyPolyStruct18 → PolynomialRingsStruct248

def IsCoreArithmeticEqPred404 : Prop := WittSubspaceNs56 → MvpolyPolySurjStruct4 → IsLogExpLePred10 → CoreArithmeticNs1008 → CoreArithmeticNs3956 → PolynomialRingsNs80 → IsMvpolyPolyIffPred22

def IsCoreArithmeticEqPred1548 : Prop := WittSubspaceNs56 → MvpolyPolySurjStruct4 → IsLogExpLePred10 → WittMvpolyPolyStruct18 → IsMvpolyPolySurjExistsPred → PolynomialRingsStruct248 →
    IsMvpolyPolyExistsPred286

def IsCoreArithmeticEqPred3040 : Prop := ConvexMeasureNs20 → MvpolyPolySurjStruct4 → IsLogExpLePred10 → IsMvpolyPolySurjExistsPred → PolynomialRingsStruct398 → PolynomialRingsStruct420 → IsMvpolyPolyIffPred34

def IsWittSubspaceEqPred1000 : Prop := ConvexMeasureNs20 → IsMvpolyPolyIffPred22 → IsMvpolyPolyExistsPred286 → IsMvpolyPolyIffPred34 → IsWittSubmoduleMatrixLePred

structure WittSubspaceNs1034 : Prop where
  val_fld_3094 : MvpolyPolySurjStruct4
  val_fld_5762 : IsLogExpLePred10
  val_fld_3016 : IsCoreArithmeticEqPred2054
  val_fld_2766 : IsCoreArithmeticEqPred150
  val_fld_1878 : IsCoreArithmeticEqPred768
  zero : CoreArithmeticNs140
  core_arithmetic_eq_lem_20278 : PolynomialRingsNs336
  trunc : PolynomialRingsNs80
  val_fld_5004 : IsCoreArithmeticEqPred2806
  val_fld_5050 : IsCoreArithmeticEqPred24
  val_fld_4088 : IsCoreArithmeticEqPred904
  val_fld_618 : IsCoreArithmeticEqPred1048
  val_fld_3832 : IsCoreArithmeticEqPred404
  val_fld_5966 : IsCoreArithmeticEqPred1548
  val_fld_6170 : IsCoreArithmeticEqPred3040
  mvpolyPolyDef_1390 : IsWittSubspaceEqPred1000

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034)
    (core_arithmetic_eq_lem_24118 : WittSubspaceNs56)
    (cells : ConvexMeasureNs20) : IsWittSubmoduleMatrixLePred := by
  have val_fld_3094 : MvpolyPolySurjStruct4 := s.val_fld_3094
  have val_fld_5762 : IsLogExpLePred10 := s.val_fld_5762
  have val_fld_3016 : WittMvpolyPolyStruct18 := s.val_fld_3016 val_fld_5762
  have val_fld_2766 : MvpolyPolyCoeffStruct50 := s.val_fld_2766 val_fld_5762
  have val_fld_1878 : CoreArithmeticNs1008 := s.val_fld_1878
    core_arithmetic_eq_lem_24118 val_fld_5762 val_fld_3016 val_fld_2766
  have zero : CoreArithmeticNs140 := s.zero
  have core_arithmetic_eq_lem_20278 : CoreArithmeticNs3956 := s.core_arithmetic_eq_lem_20278 zero
  have trunc : PolynomialRingsNs80 := s.trunc
  have val_fld_5004 : IsMvpolyPolySurjExistsPred := s.val_fld_5004 core_arithmetic_eq_lem_24118 val_fld_1878
  have val_fld_5050 : PolynomialRingsStruct398 := s.val_fld_5050 core_arithmetic_eq_lem_24118 val_fld_5762
  have val_fld_4088 : PolynomialRingsStruct420 := s.val_fld_4088 core_arithmetic_eq_lem_24118 val_fld_5762
  have val_fld_618 : PolynomialRingsStruct248 := s.val_fld_618 cells val_fld_3016
  have val_fld_3832 : IsMvpolyPolyIffPred22 := s.val_fld_3832
    core_arithmetic_eq_lem_24118 val_fld_3094 val_fld_5762 val_fld_1878 core_arithmetic_eq_lem_20278 trunc
  have val_fld_5966 : IsMvpolyPolyExistsPred286 := s.val_fld_5966
    core_arithmetic_eq_lem_24118 val_fld_3094 val_fld_5762 val_fld_3016 val_fld_5004 val_fld_618
  have val_fld_6170 : IsMvpolyPolyIffPred34 := s.val_fld_6170
    cells val_fld_3094 val_fld_5762 val_fld_5004 val_fld_5050 val_fld_4088
  have mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred := s.mvpolyPolyDef_1390
    cells val_fld_3832 val_fld_5966 val_fld_6170
  exact mvpolyPolyDef_1390

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
