import Proofs.WittSubspace.CoreArithmeticNs2162ArtinGaloisNs20

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120

def IsCoreArithmeticEqPred2522 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500

def IsCoreArithmeticEqPred2214 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → PolynomialRingsNs2298

def IsCoreArithmeticEqPred2040 : Prop := IsMvpolyPolyDegLtPred4 → PolynomialRingsNs100

def IsCoreArithmeticEqPred2742 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → WittSubspaceStruct34

def IsCoreArithmeticEqPred378 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → WittSubspaceStruct34 → WittSubspaceStruct136

def IsCoreArithmeticEqPred770 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → PolynomialRingsNs2298 → WittSubspaceStruct34 → WittSubspaceStruct136 → PolynomialRingsStruct124

def IsCoreArithmeticEqPred1670 : Prop := IsMvpolyPolyDegLtPred4 → PolynomialRingsNs100 → IsMvpolyPolyIffPred32

def IsCoreArithmeticEqPred906 : Prop := IsMvpolyPolyDegLtPred4 → HeightTransfer

def IsCoreArithmeticEqPred2446 : Prop := IsMvpolyPolyDegLtPred4 → IsMvpolyPolyIffPred32 → IsMvpolyPolyIffPred24

def IsCoreArithmeticEqPred1276 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → IsMvpolyPolyExistsPred104

def IsCoreArithmeticEqPred1932 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → PolynomialRingsNs100 → WittSubspaceStruct34 → HeightTransfer → IsMvpolyPolyIffPred18

def IsWittSubspaceEqPred1000 : Prop := IsMvpolyPolyDegLtPred4 → WittSubspaceStruct34 → IsMvpolyPolyIffPred24 → IsMvpolyPolyExistsPred104 → IsMvpolyPolyIffPred18 → IsWittSubmoduleMatrixLePred

def IsCoreArithmeticEqPred1782 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → WittSubspaceStruct34 → MatrixLinearNs28

def IsCoreArithmeticEqPred2372 : Prop := IsMvpolyPolyDegLtPred4 → WittSubspaceStruct34 → MatrixLinearNs28 → IsFinPlaceEqPred4

def IsCoreArithmeticEqPred434 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → WittSubspaceStruct34 → MatrixLinearNs28 → IsFinPlaceLtPred

def IsCoreArithmeticEqPred2994 : Prop := IsMvpolyPolyDegLtPred4 → CoreArithmeticStruct500 → WittSubspaceStruct34 → FinPlaceInjStruct2

def IsCoreArithmeticEqPred2180 : Prop := IsMvpolyPolyDegLtPred4 → WittSubspaceStruct34 → MatrixLinearNs28 → IsFinPlaceLtPred → FinPlaceInjStruct2 → IsPolynomialRingsExistsPred390

def IsCoreArithmeticEqPred2212 : Prop := IsMvpolyPolyDegLtPred4 → WittSubspaceStruct34 → MatrixLinearNs28 → IsPolynomialRingsEqPred664

def IsCoreArithmeticEqPred2126 : Prop := IsMvpolyPolyDegLtPred4 → IsPolynomialRingsEqPred1182

structure WittSubspaceNs1034 : Prop where
  core_arithmetic_eq_lem_4442 : IsCoreArithmeticEqPred2522
  val_fld_2944 : IsCoreArithmeticEqPred2214
  linear : IsCoreArithmeticEqPred2040
  val_fld_2018 : IsCoreArithmeticEqPred2742
  val_fld_3792 : IsCoreArithmeticEqPred378
  val_fld_2182 : IsCoreArithmeticEqPred770
  val_fld_5844 : IsCoreArithmeticEqPred1670
  transfer : IsCoreArithmeticEqPred906
  val_fld_1486 : IsCoreArithmeticEqPred2446
  val_fld_1474 : IsCoreArithmeticEqPred1276
  val_fld_2380 : IsCoreArithmeticEqPred1932
  mvpolyPolyDef_1390 : IsWittSubspaceEqPred1000
  table : IsCoreArithmeticEqPred1782
  val_fld_2516 : IsCoreArithmeticEqPred2372
  val_fld_6666 : IsCoreArithmeticEqPred434
  val_fld_4134 : IsCoreArithmeticEqPred2994
  val_fld_2564 : IsCoreArithmeticEqPred2180
  val_fld_6694 : IsCoreArithmeticEqPred2212
  val_fld_5432 : IsCoreArithmeticEqPred2126
  val_fld_3824 : IsPolynomialRingsEqPred756

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034)
    (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) : IsArtinGaloisEqPred696 := by
  have core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500 := s.core_arithmetic_eq_lem_4442 core_arithmetic_eq_lem_11594
  have val_fld_2944 : PolynomialRingsNs2298 := s.val_fld_2944 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442
  have linear : PolynomialRingsNs100 := s.linear core_arithmetic_eq_lem_11594
  have val_fld_2018 : WittSubspaceStruct34 := s.val_fld_2018 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442
  have val_fld_3792 : WittSubspaceStruct136 := s.val_fld_3792 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018
  have val_fld_2182 : PolynomialRingsStruct124 := s.val_fld_2182
    core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2944 val_fld_2018 val_fld_3792
  have val_fld_5844 : IsMvpolyPolyIffPred32 := s.val_fld_5844 core_arithmetic_eq_lem_11594 linear
  have transfer : HeightTransfer := s.transfer core_arithmetic_eq_lem_11594
  have val_fld_1486 : IsMvpolyPolyIffPred24 := s.val_fld_1486 core_arithmetic_eq_lem_11594 val_fld_5844
  have val_fld_1474 : IsMvpolyPolyExistsPred104 := s.val_fld_1474 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442
  have val_fld_2380 : IsMvpolyPolyIffPred18 := s.val_fld_2380
    core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 linear val_fld_2018 transfer
  have mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred := s.mvpolyPolyDef_1390
    core_arithmetic_eq_lem_11594 val_fld_2018 val_fld_1486 val_fld_1474 val_fld_2380
  have table : MatrixLinearNs28 := s.table core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018
  have val_fld_2516 : IsFinPlaceEqPred4 := s.val_fld_2516 core_arithmetic_eq_lem_11594 val_fld_2018 table
  have val_fld_6666 : IsFinPlaceLtPred := s.val_fld_6666
    core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018 table
  have val_fld_4134 : FinPlaceInjStruct2 := s.val_fld_4134 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018
  have val_fld_2564 : IsPolynomialRingsExistsPred390 := s.val_fld_2564
    core_arithmetic_eq_lem_11594 val_fld_2018 table val_fld_6666 val_fld_4134
  have val_fld_6694 : IsPolynomialRingsEqPred664 := s.val_fld_6694 core_arithmetic_eq_lem_11594 val_fld_2018 table
  have val_fld_5432 : IsPolynomialRingsEqPred1182 := s.val_fld_5432 core_arithmetic_eq_lem_11594
  have val_fld_3824 : IsPolynomialRingsEqPred756 := s.val_fld_3824
  exact ⟨core_arithmetic_eq_lem_4442, val_fld_2018, val_fld_2182, table, mvpolyPolyDef_1390, val_fld_2516, val_fld_2564, val_fld_6694, val_fld_5432, val_fld_3824⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
