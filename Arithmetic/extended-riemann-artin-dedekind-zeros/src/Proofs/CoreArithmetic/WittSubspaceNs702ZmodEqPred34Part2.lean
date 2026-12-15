module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsZmodEqPred34 : Prop := IsPrimeZmodEqPred8 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ (m + 1))) a, MatrixLinearNs1134 (fun ω α => E α ω) →
    coreArithmeticDef_1760 R E 1 a = S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) E a

def WittSubspaceNs658 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittSubspaceNs46 p)) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    (∀ α l, (p : WittSubspaceNs46 p) ^ (m + 1) ∣ w α l - w' α l) → coreArithmeticDef_1760 R Z w a = coreArithmeticDef_1760 R Z w' a

def WittSubspaceNs166 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ (m + 1))) (w : Matrix σ A (WittSubspaceNs46 p)) a
    (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → g • coreArithmeticDef_1760 R Z w a = coreArithmeticDef_1760 R (fun α => convex_measure_eq_lem_1760 g (Z α)) w a

def IsMatrixSumZmodEqPred : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs296 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : CoreArithmeticStruct96 S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → towerBound → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittSubspaceNs46 p)) a, MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame w →
    coreArithmeticDef_1760 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      coreArithmeticDef_1760 R Z (w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) a

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
