import Proofs.PolynomialRings.ArtinGaloisNs2722CoeffTotDeg

namespace Arithmetic2.ArtinGaloisNs2722

def IsArtinGaloisEqPred2224 : Prop :=
  PolynomialRingsStruct332 → Integral

def IsCoreArithmeticEqPred1856 : Prop :=
  WittSubspaceNs904.MvpolyPolyStruct278 → ValAbsStruct14

def IsCoreArithmeticEqPred2962 : Prop :=
  ValStruct20 → ValAbsStruct14 → AbsStruct74

def MatrixLinearNs1810 : Prop :=
  Integral → AbsStruct74 → MvpolyPolyStruct348

def PolynomialRingsNs2116 : Prop :=
  WittSubspaceNs904.ArtinGaloisStruct396 → ArtinGaloisCoreNs2

def IsCoreArithmeticEqPred392 : Prop :=
  ValStruct8 → PolynomialRingsDerivativeNs → ValStruct12 → ArtinGaloisCoreNs2 → IsSumMatrixExistsPred

def IsCoreArithmeticEqPred3048 : Prop :=
  WittSubspaceNs904.IdealValProdStruct → MatrixDetStruct18

def CombinatoricsGraphValNs : Prop :=
  WittSubspaceNs904.IsPrimeEqPred → WittSubspaceNs904.IdealValProdStruct → MatrixDetStruct18 → IsMatrixLinearEqZeroPred40

def IsCoreArithmeticEqPred304 : Prop :=
  WittSubspaceNs904.IdealValProdStruct → PolynomialRingsStruct254 → PolynomialRingsStruct360 → ArtinGaloisCoreNs2 → IsSumMatrixExistsPred → IsMatrixLinearEqZeroPred40 → PolyNatDegStruct2 → IsValMemPred

def IsCoreArithmeticEqPred992 : Prop :=
  PolynomialRingsStruct332 → PolynomialRingsStruct444

def CoreArithmeticNs3778 : Prop :=
  ValStruct8 → PolynomialRingsDerivativeNs → ValStruct12 → CoreArithmeticNs136

def IsCoreArithmeticEqPred1362 : Prop :=
  WittSubspaceNs904.IsPrimeEqPred → WittSubspaceNs904.IdealValProdStruct → ValStruct8 → ArtinGaloisCoreNs2 → ValStruct52

def IsCoreArithmeticEqPred2712 : Prop :=
  ValStruct8 → PolynomialRingsStruct360 → IsValMemPred → PolynomialRingsStruct444 → PolynomialRingsStruct352 → CoreArithmeticNs136 → ValStruct52 → PolynomialRingsStruct4

structure WittSubspaceNs1034 : Prop where
  val_fld_5590 : PolynomialRingsStruct332
  integral : IsArtinGaloisEqPred2224
  val_fld_1942 : ValStruct20
  val_fld_3574 : IsCoreArithmeticEqPred1856
  val_fld_6166 : IsCoreArithmeticEqPred2962
  val_fld_204 : MatrixLinearNs1810
  val_fld_1006 : ValStruct8
  radical : PolynomialRingsDerivativeNs
  val_fld_6408 : ValStruct12
  val_fld_1598 : PolynomialRingsStruct254
  val_fld_6630 : PolynomialRingsStruct360
  discr_log_prime_le_lem : PolynomialRingsNs2116
  sum_eq_lem_856 : IsCoreArithmeticEqPred392
  val_fld_772 : IsCoreArithmeticEqPred3048
  vertical : CombinatoricsGraphValNs
  val_fld_266 : PolyNatDegStruct2
  val_fld_5524 : IsCoreArithmeticEqPred304
  val_fld_1356 : IsCoreArithmeticEqPred992
  val_fld_2026 : PolynomialRingsStruct352
  multiplicity : CoreArithmeticNs3778
  primeDef_102 : IsCoreArithmeticEqPred1362
  val_fld_5520 : IsCoreArithmeticEqPred2712

theorem core_arithmetic_prop_lem_1368 (s : WittSubspaceNs1034)
    (core_arithmetic_eq_lem_8054 : WittSubspaceNs904.MvpolyPolyStruct278)
    (val_fld_5374 : WittSubspaceNs904.ArtinGaloisStruct396)
    (localFrame : WittSubspaceNs904.IdealValProdStruct)
    (evaluation : WittSubspaceNs904.IsPrimeEqPred) :
    Integral ∧ PolynomialRingsStruct4 ∧ AbsStruct74 ∧ MvpolyPolyStruct348 := by
  have val_fld_5590 : PolynomialRingsStruct332 :=
    s.val_fld_5590
  have integral : Integral :=
    s.integral val_fld_5590
  have val_fld_1942 : ValStruct20 :=
    s.val_fld_1942
  have val_fld_3574 : ValAbsStruct14 :=
    s.val_fld_3574 core_arithmetic_eq_lem_8054
  have val_fld_6166 : AbsStruct74 :=
    s.val_fld_6166 val_fld_1942 val_fld_3574
  have val_fld_204 : MvpolyPolyStruct348 :=
    s.val_fld_204 integral val_fld_6166
  have val_fld_1006 : ValStruct8 :=
    s.val_fld_1006
  have radical : PolynomialRingsDerivativeNs :=
    s.radical
  have val_fld_6408 : ValStruct12 :=
    s.val_fld_6408
  have val_fld_1598 : PolynomialRingsStruct254 :=
    s.val_fld_1598
  have val_fld_6630 : PolynomialRingsStruct360 :=
    s.val_fld_6630
  have discr_log_prime_le_lem : ArtinGaloisCoreNs2 :=
    s.discr_log_prime_le_lem val_fld_5374
  have sum_eq_lem_856 : IsSumMatrixExistsPred :=
    s.sum_eq_lem_856 val_fld_1006 radical val_fld_6408 discr_log_prime_le_lem
  have val_fld_772 : MatrixDetStruct18 :=
    s.val_fld_772 localFrame
  have vertical : IsMatrixLinearEqZeroPred40 :=
    s.vertical evaluation localFrame val_fld_772
  have val_fld_266 : PolyNatDegStruct2 :=
    s.val_fld_266
  have val_fld_5524 : IsValMemPred :=
    s.val_fld_5524 localFrame val_fld_1598 val_fld_6630 discr_log_prime_le_lem sum_eq_lem_856 vertical val_fld_266
  have val_fld_1356 : PolynomialRingsStruct444 :=
    s.val_fld_1356 val_fld_5590
  have val_fld_2026 : PolynomialRingsStruct352 :=
    s.val_fld_2026
  have multiplicity : CoreArithmeticNs136 :=
    s.multiplicity val_fld_1006 radical val_fld_6408
  have primeDef_102 : ValStruct52 :=
    s.primeDef_102 evaluation localFrame val_fld_1006 discr_log_prime_le_lem
  have val_fld_5520 : PolynomialRingsStruct4 :=
    s.val_fld_5520 val_fld_1006 val_fld_6630 val_fld_5524 val_fld_1356 val_fld_2026 multiplicity primeDef_102
  exact ⟨integral, val_fld_5520, val_fld_6166, val_fld_204⟩

end Arithmetic2.ArtinGaloisNs2722
