module

public import Proofs.ConvexMeasure.HeightsZmodEq336Part2
public import Proofs.ConvexMeasure.PlaceConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1968ShiftPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoinPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672Part2
public import Proofs.ConvexMeasure.HeightsCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

def logSumDef_22 (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ (φ * m.factorization ℓ) U U'

theorem core_arithmetic_eq_lem_19728 {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.logSumDef_22 m φ U U' = logSumDef_22 S.A m φ U U' := rfl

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

def PolynomialRingsNs606 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  logSumDef_22 A m φ (U ⊔ U') V ≤ logSumDef_22 A m φ U V + logSumDef_22 A m φ U' V + logPrimeAbsDef A U U' ∧
  logSumDef_22 A m φ V (U ⊓ U') ≤ logSumDef_22 A m φ V U + logSumDef_22 A m φ V U' + logPrimeAbsDef A U U'

def IsLogLePred6 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  Real.log m * φ * rel U U' - logSumDef_22 A m φ U U' ≤ logPrimeAbsDef A U U'

def CoreArithmeticNs2568 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - logSumDef_22 A (m f) (φ f) U U') ≤ logPrimeAbsDef A U U'

def IsCoreArithmeticLePred400 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  0 ≤ logPrimeAbsDef A U U' ∧ logPrimeAbsDef A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def CoreArithmeticNs1616 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : ArtinGaloisJoinNs α),
  x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → A.ConvexMeasureNs104 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ absPrimeAbsDef x * (D + 4)

def PolynomialRingsNs526 : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def IsLogPrimeCardExistsPred6 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def ArtinGaloisNs1956 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  convexMeasureDef_34 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.matrixPrimeDef_8 P U U' ∧
  convexMeasureDef_34 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.matrixPrimeDef_8 P U U'

def ArtinGaloisNs2232 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : ArtinGaloisJoinNs α), x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a)) →
  convexMeasureDef_34 (A.red P (x.eval f)) (x.eval V) ≤ IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + IsPrimeAbsPropPred2 A P f x

def CoreArithmeticNs180 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : ArtinGaloisJoinNs α),
  x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ absPrimeAbsDef x * (4 + absPrimeAbsDef x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → IsPrimeAbsPropPred2 A P f x ≤ absPrimeAbsDef x * η

end Arithmetic2.E.CoreArithmeticNs908
