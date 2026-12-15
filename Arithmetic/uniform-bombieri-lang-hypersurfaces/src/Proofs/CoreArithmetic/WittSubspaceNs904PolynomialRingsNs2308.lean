import Proofs.ArtinGalois.WittSubspaceNs904Power2

namespace Arithmetic2.WittSubspaceNs904

def PolynomialRingsNs2308 : Prop := GaloisStruct16 → GaloisStruct4 → ArtinGaloisStruct396

def IsCoreArithmeticEqPred2254 : Prop := ArtinGaloisStruct396 → PolyDerivCoeffStruct2

def ArtinGaloisNs266 : Prop := PolyDerivCoeffStruct2 → ArtinGaloisStruct272 → ArtinGaloisStruct92

def MatrixLinearNs558 : Prop := ArtinGaloisStruct92 → IdealValProdStruct

def IsCoreArithmeticEqPred2348 : Prop := IdealValProdStruct → IsPrimeEqPred → WittSubspaceNs28

def IsCoreArithmeticEqPred2666 : Prop := IdealValProdStruct → IsPrimeEqPred → ArtinGaloisStruct570

def IsCoreArithmeticEqPred526 : Prop := ValStruct → ValStruct30 → ArtinGaloisStruct98 → ArtinGaloisStruct570 → ArtinGaloisStruct428

def IsCoreArithmeticEqPred864 : Prop := Frames2 → WittSubspaceNs28 → ArtinGaloisStruct428 → LogHeightFinrankStruct10

def IsCoreArithmeticEqPred920 : Prop := LogHeightFinrankStruct10 → MvpolyPolyStruct72 → MvpolyPolyFinrankStruct12

def IsCoreArithmeticEqPred732 : Prop := MvpolyPolyFinrankStruct12 → MvpolyPolyFinPlaceStruct8

def IsCoreArithmeticEqPred2854 : Prop := MvpolyPolyFinPlaceStruct8 → ArtinGaloisStruct304

structure WittSubspaceNs1034 : Prop where
  val_fld_2738 : GaloisStruct16
  val_fld_2080 : GaloisStruct4
  val_fld_5374 : PolynomialRingsNs2308
  linear_recurrence_eq_lem_342 : IsCoreArithmeticEqPred2254
  val_fld_300 : ArtinGaloisStruct272
  retraction : ArtinGaloisNs266
  localFrame : MatrixLinearNs558
  evaluation : IsPrimeEqPred
  compactness : ValStruct
  val_fld_3928 : ValStruct30
  val_fld_5802 : ArtinGaloisStruct98
  polynomial_rings_eq_lem_3438 : IsCoreArithmeticEqPred2348
  val_fld_5008 : IsCoreArithmeticEqPred2666
  val_fld_1170 : IsCoreArithmeticEqPred526
  val_fld_2016 : IsCoreArithmeticEqPred864
  val_fld_5208 : MvpolyPolyStruct72
  core_arithmetic_eq_lem_18594 : IsCoreArithmeticEqPred920
  core_arithmetic_eq_lem_18018 : IsCoreArithmeticEqPred732
  core_arithmetic_eq_lem_13574 : IsCoreArithmeticEqPred2854

theorem core_arithmetic_prop_lem_1368 (s : WittSubspaceNs1034) (frames : Frames2) : MvpolyPolyFinrankStruct12 ∧ MvpolyPolyFinPlaceStruct8 ∧ ArtinGaloisStruct304 := by
  have val_fld_2738 : GaloisStruct16 := s.val_fld_2738
  have val_fld_2080 : GaloisStruct4 := s.val_fld_2080
  have val_fld_5374 : ArtinGaloisStruct396 := s.val_fld_5374 val_fld_2738 val_fld_2080
  have linear_recurrence_eq_lem_342 : PolyDerivCoeffStruct2 := s.linear_recurrence_eq_lem_342 val_fld_5374
  have val_fld_300 : ArtinGaloisStruct272 := s.val_fld_300
  have retraction : ArtinGaloisStruct92 := s.retraction linear_recurrence_eq_lem_342 val_fld_300
  have localFrame : IdealValProdStruct := s.localFrame retraction
  have evaluation : IsPrimeEqPred := s.evaluation
  have compactness : ValStruct := s.compactness
  have val_fld_3928 : ValStruct30 := s.val_fld_3928
  have val_fld_5802 : ArtinGaloisStruct98 := s.val_fld_5802
  have polynomial_rings_eq_lem_3438 : WittSubspaceNs28 := s.polynomial_rings_eq_lem_3438 localFrame evaluation
  have val_fld_5008 : ArtinGaloisStruct570 := s.val_fld_5008 localFrame evaluation
  have val_fld_1170 : ArtinGaloisStruct428 := s.val_fld_1170 compactness val_fld_3928 val_fld_5802 val_fld_5008
  have val_fld_2016 : LogHeightFinrankStruct10 := s.val_fld_2016 frames polynomial_rings_eq_lem_3438 val_fld_1170
  have val_fld_5208 : MvpolyPolyStruct72 := s.val_fld_5208
  have core_arithmetic_eq_lem_18594 : MvpolyPolyFinrankStruct12 := s.core_arithmetic_eq_lem_18594 val_fld_2016 val_fld_5208
  have core_arithmetic_eq_lem_18018 : MvpolyPolyFinPlaceStruct8 := s.core_arithmetic_eq_lem_18018 core_arithmetic_eq_lem_18594
  have core_arithmetic_eq_lem_13574 : ArtinGaloisStruct304 := s.core_arithmetic_eq_lem_13574 core_arithmetic_eq_lem_18018
  exact ⟨core_arithmetic_eq_lem_18594, core_arithmetic_eq_lem_18018, core_arithmetic_eq_lem_13574⟩

end Arithmetic2.WittSubspaceNs904
