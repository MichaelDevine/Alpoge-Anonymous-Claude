module
public import Proofs.CoreArithmetic.MatrixLinearNs768WittSubspaceNs958
public import Proofs.AbelianHeights.LangLogHeightFinrank
public import Proofs.AbelianHeights.WittSubspaceNs424MvpolyPolyFinrank

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 PolynomialRingsNs14 HeightTransfer TensorLiouvilleTellNs

structure CoreArithmeticStruct370 (G : ℕ → ℕ) : Prop where
  core_arithmetic_eq_lem_13418 : WittSubspaceNs958 G
  all : PolynomialRingsNs2120 G
  core_arithmetic_eq_lem_19256 : IsMvpolyPolyLePred30 G
  core_arithmetic_eq_lem_18852 : AbelianHeightsPointNs4 G
  val_fld_2088 : IsMvpolyPolyIdealExistsPred148 G
  product : PolynomialRingsNs52.IsMvpolyPolyIdealExistsPred100 G fun _ => True
  next : IsCardExistsPred100 G
  polynomialRingsDef_506 : Field.IsMvpolyPolyExistsPred48 G
  val_fld_5852 : MatrixLinearNs1978 G
  val_fld_40 : AbelianHeightsNs480 G
  card_le_lem_860 : IsInfPlaceFinPlaceLogHeightExistsPred G
  mvpolyPolySuppDef_58 : PolynomialRingsNs1824 G
  sumDef_416 : Lang.AbelianHeightsNs158 G
  lang : Lang.IsLogHeightFinrankLePred12 G (wittSubspaceDef_390 G)

def IsCoreArithmeticEqPred366 (G : ℕ → ℕ) : Prop := ∀ d, WittSubspaceNs424.IsMvpolyPolyFinrankNeZeroPred6 d (fun n => G (n + d)) fun n => G (n + d)

structure CoreArithmeticStruct480 (G : ℕ → ℕ) : Prop where
  weak : CoreArithmeticStruct370 G
  artin_galois_iff_of_mvpoly_poly_lem_72 : Local2 G
  adjoin : CoreArithmeticNs3170 G → CoreArithmeticNs3494 (jump^[2] G) (IsWittSubspaceLePred G)
  free : IsMatrixLinearEqPred282 G fun _ => True
  pole : ArtinGaloisValuesNs6 G
  tower : CoreArithmeticNs3956 G
  all : IsCoreArithmeticEqPred762 G
  core_arithmetic_eq_lem_19256 : IsMvpolyPolyFinrankLePred G
  core_arithmetic_eq_lem_18852 : IsFinrankExistsPred64 G
  matrix_linear_dvd_of_ideal_prime_lem : IsCoreArithmeticEqPred366 G
  lang : Lang.IsLogHeightFinrankLePred16 G G
  combinatorics_graph_eq_lem_5172 : NcardAbsStruct10 G
  wittSubspaceDef_326 : IsPolyCoeffNatDegNeZeroPred4 G
  polynomialRingsDef_804 : ArtinGaloisNs2460 G
  transfer : IsValExistsPred32 G
  kernel : IsMvpolyPolySumExistsPred12 G
  relative : IsMvpolyPolySumLePred4 G
  push : IsSumEqPred18 G

def coreArithmeticDef_2840 (g : ℕ) : ℕ := ack 13 (g + 5)

def coreArithmeticDef_2614 : ℕ → ℕ := jump^[10] fun b => ack (4 * b + 21) (b + 5)

def IsCoreArithmeticEqPred2984 : Prop := PolynomialRingsNs106.IsWittSubspaceEqZeroPred10 → ∀ G G', Lift G G' → IsMvpolyPolyFinrankLePred G → IsInfPlaceFinPlaceLogHeightExistsPred G →
  PolynomialRingsNs1824 G → IsCoreArithmeticEqPred366 G'
def IsComputableEqPred30 : Prop := CoreArithmeticNs3170 coreArithmeticDef_2840 ∧ Computable coreArithmeticDef_2840 ∧ CoreArithmeticNs3494 coreArithmeticDef_2840 CoreArithmeticStruct370
def IsComputableEqPred54 : Prop := CoreArithmeticNs3170 coreArithmeticDef_2614 ∧ Computable coreArithmeticDef_2614 ∧ CoreArithmeticNs3494 coreArithmeticDef_2614 CoreArithmeticStruct480

end Arithmetic2.V.MatrixLinearNs768
