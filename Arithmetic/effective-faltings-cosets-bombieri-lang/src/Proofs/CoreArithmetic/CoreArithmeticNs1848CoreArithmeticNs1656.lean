module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmetic936

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.MatrixLinearNs768 PolynomialRingsNs14 HeightTransfer TensorLiouvilleTellNs

def CoreArithmeticNs1656 : Prop := IsCoreArithmeticEqPred1716 coreArithmeticDef_936

def IsCoreArithmeticEqPred2946 : Prop := IsCoreArithmeticEqPred2882 0 fun G => CoreArithmeticNs3170 G → CoreArithmeticNs3494 (jump^[2] G) (IsWittSubspaceLePred G)

def IsCoreArithmeticEqPred2960 : Prop := IsCoreArithmeticEqPred2882 4 ArtinGaloisValuesNs6

def IsCoreArithmeticEqPred784 : Prop := IsCoreArithmeticEqPred2882 4 CoreArithmeticNs3956

def CoreArithmeticNs1544 : Prop := IsCoreArithmeticEqPred2882 8 WittSubspacePointNs2

def IsCoreArithmeticEqPred1920 : Prop := IsCoreArithmeticEqPred2882 9 IsCoreArithmeticEqPred762

def CoreArithmeticNs1804 : Prop := IsCoreArithmeticEqPred2882 10 IsMvpolyPolyFinrankLePred

def CoreArithmeticNs394 : Prop := IsCoreArithmeticEqPred2882 10 IsFinrankExistsPred64

def IsCoreArithmeticEqPred2130 : Prop := IsCoreArithmeticEqPred2882 10 IsCoreArithmeticEqPred366

def IsCoreArithmeticEqPred1030 : Prop := IsCoreArithmeticEqPred2882 10 fun G => Lang.IsLogHeightFinrankLePred16 G G

def IsCoreArithmeticEqPred1708 : Prop := IsCoreArithmeticEqPred2882 1 NcardAbsStruct10

def IsCoreArithmeticEqPred1922 : Prop := IsCoreArithmeticEqPred2882 1 IsPolyCoeffNatDegNeZeroPred4

def IsCoreArithmeticEqPred1298 : Prop := IsCoreArithmeticEqPred2882 1 ArtinGaloisNs2460

def IsCoreArithmeticEqPred2598 : Prop := IsCoreArithmeticEqPred2882 1 IsValExistsPred32

def IsCoreArithmeticEqPred608 : Prop := IsCoreArithmeticEqPred2882 1 IsMvpolyPolySumExistsPred12

def IsCoreArithmeticEqPred1074 : Prop := IsCoreArithmeticEqPred2882 1 IsMvpolyPolySumLePred4

def CoreArithmeticNs1068 : Prop := IsCoreArithmeticEqPred2882 1 IsSumEqPred18

def PolynomialRingsNs276 : Prop := ∀ (d : ℕ) (e C e' C' : ℕ → ℕ), (∀ n, e n ≤ e' n) → (∀ n, C n ≤ C' n) →
  WittSubspaceNs424.IsMvpolyPolyFinrankNeZeroPred6 d e C → WittSubspaceNs424.IsMvpolyPolyFinrankNeZeroPred6 d e' C'

def AbelianHeightsNs238 : Prop := Lang.IsAbelianHeightsEqPred1110

def IsComputableEqPred140 : Prop := Computable coreArithmeticDef_2614

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
