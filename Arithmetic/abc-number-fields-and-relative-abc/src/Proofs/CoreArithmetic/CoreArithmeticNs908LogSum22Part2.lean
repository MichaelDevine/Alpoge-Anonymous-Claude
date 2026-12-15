import Proofs.ConvexMeasure.HeightsZmodEq336
import Proofs.ConvexMeasure.PlaceConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1968Shift
import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoin
import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672
import Proofs.ConvexMeasure.HeightsCoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart13
import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370

section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

def logSumDef_22 (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ (φ * m.factorization ℓ) U U'

def logPrimeAbsDef (A : MatrixLinearNs110) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U'

def absPrimeAbsDef {α : Type} : ArtinGaloisJoinNs α → ℕ
  | .atom _ => 1
  | .sup x y => absPrimeAbsDef x + absPrimeAbsDef y
  | .inf x y => absPrimeAbsDef x + absPrimeAbsDef y

def IsPrimeAbsPropPred8 {α : Type} (g : α → ℝ) : ArtinGaloisJoinNs α → ℝ
  | .atom a => g a
  | .sup x y => IsPrimeAbsPropPred8 g x + IsPrimeAbsPropPred8 g y
  | .inf x y => IsPrimeAbsPropPred8 g x + IsPrimeAbsPropPred8 g y

def IsPrimeAbsPropPred2 (A : MatrixLinearNs110) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : ArtinGaloisJoinNs α → ℝ
  | .atom _ => 0
  | .sup x y => IsPrimeAbsPropPred2 A P f x + IsPrimeAbsPropPred2 A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f)
  | .inf x y => IsPrimeAbsPropPred2 A P f x + IsPrimeAbsPropPred2 A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f)

def CoreArithmeticNs3744 : Prop := ∀ (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logSumDef_22 A m φ U U' ∧ logSumDef_22 A m φ U U' ≤ Real.log m * φ * rel U U'

def EuclideanPlaneR2 : Prop := ∀ (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' h_step_hyp_4496 : A.M.Sub Unit), 0 ≤ φ →
  logSumDef_22 A m φ U h_step_hyp_4496 ≤ logSumDef_22 A m φ U U' + logSumDef_22 A m φ U' h_step_hyp_4496

def IsCoreArithmeticLePred400 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  0 ≤ logPrimeAbsDef A U U' ∧ logPrimeAbsDef A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def CoreArithmeticNs1616 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : ArtinGaloisJoinNs α),
  x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → A.ConvexMeasureNs104 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤
      absPrimeAbsDef x * (D + 4)

def PolynomialRingsNs526 : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def IsLogPrimeCardExistsPred6 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def ArtinGaloisNs1956 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U →
    A.ConvexMeasureNs104 U' →
  convexMeasureDef_34 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.matrixPrimeDef_8 P U U' ∧
  convexMeasureDef_34 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.matrixPrimeDef_8 P U U'

def ArtinGaloisNs2232 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : ArtinGaloisJoinNs α), x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a)) →
  convexMeasureDef_34 (A.red P (x.eval f)) (x.eval V) ≤ IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + IsPrimeAbsPropPred2 A P f x

def CoreArithmeticNs180 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : ArtinGaloisJoinNs α),
  x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ absPrimeAbsDef x * (4 + absPrimeAbsDef x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → IsPrimeAbsPropPred2 A P f x ≤ absPrimeAbsDef x * η

end Arithmetic2.E.CoreArithmeticNs908
