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

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2860
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

def logSumDef_28 (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ (φ * m.factorization ℓ) U U'

def logPrimeAbsDef_2 (A : MatrixLinearNs110) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U'

def absPrimeAbsDef_2 {α : Type} : ArtinGaloisJoinNs α → ℕ
  | .atom _ => 1
  | .sup x y => absPrimeAbsDef_2 x + absPrimeAbsDef_2 y
  | .inf x y => absPrimeAbsDef_2 x + absPrimeAbsDef_2 y

def IsPrimeAbsPropPred6 {α : Type} (g : α → ℝ) : ArtinGaloisJoinNs α → ℝ
  | .atom a => g a
  | .sup x y => IsPrimeAbsPropPred6 g x + IsPrimeAbsPropPred6 g y
  | .inf x y => IsPrimeAbsPropPred6 g x + IsPrimeAbsPropPred6 g y

def IsPrimeAbsPropPred (A : MatrixLinearNs110) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : ArtinGaloisJoinNs α → ℝ
  | .atom _ => 0
  | .sup x y => IsPrimeAbsPropPred A P f x + IsPrimeAbsPropPred A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f)
  | .inf x y => IsPrimeAbsPropPred A P f x + IsPrimeAbsPropPred A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f)

def IsLogLePred46 : Prop := ∀ (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logSumDef_28 A m φ U U' ∧ logSumDef_28 A m φ U U' ≤ Real.log m * φ * rel U U'

def IsCoreArithmeticLePred150 : Prop :=
  ∀ (A : MatrixLinearNs110) (m : ℕ) (φ : ℝ) (U U' h_step_hyp_4496 : A.M.Sub Unit), 0 ≤ φ →
    logSumDef_28 A m φ U h_step_hyp_4496 ≤ logSumDef_28 A m φ U U' + logSumDef_28 A m φ U' h_step_hyp_4496

def IsCoreArithmeticLePred34 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    0 ≤ logPrimeAbsDef_2 A U U' ∧ logPrimeAbsDef_2 A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def IsCoreArithmeticLePred78 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : ArtinGaloisJoinNs α),
    x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) →
      A.ConvexMeasureNs104 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ absPrimeAbsDef_2 x * (D + 4)

def IsLogPrimeCardExistsPred8 : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def IsLogPrimeCardExistsPred : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def IsLogPrimeCardExistsPred10 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : ArtinGaloisJoinNs α),
    x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ absPrimeAbsDef_2 x * (4 + absPrimeAbsDef_2 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → IsPrimeAbsPropPred A P f x ≤ absPrimeAbsDef_2 x * η

def IsPrimeLePred124 : Prop :=
  ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    convexMeasureDef_34 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.matrixPrimeDef_8 P U U' ∧
    convexMeasureDef_34 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.matrixPrimeDef_8 P U U'

def IsPrimeLePred : Prop :=
  ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : ArtinGaloisJoinNs α), x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a)) →
    convexMeasureDef_34 (A.red P (x.eval f)) (x.eval V) ≤
      IsPrimeAbsPropPred6 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + IsPrimeAbsPropPred A P f x

def IsLogPrimeCardExistsPred4 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : ArtinGaloisJoinNs α),
    x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ absPrimeAbsDef_2 x * (4 + absPrimeAbsDef_2 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        convexMeasureDef_34 (A.red P (x.eval f)) (x.eval V) ≤
          IsPrimeAbsPropPred6 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + absPrimeAbsDef_2 x * η

def IsSqrtAbsLePred : Prop := ∀ (d b b' : ℝ), 0 < d →
  |IsAbsLePred54 d b - IsAbsLePred54 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def SqrtStruct : Prop := ∀ (L : Type) [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) (v : ℝ≥0), 0 < v →
  y.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = IsAbsLePred54 (Real.sqrt v) c

def SqrtStruct2 : Prop :=
  ∀ (L : Type) [CoreArithmeticExtendNs4 L] (x w : FilteredRingGrading L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    convexMeasureDef_34 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def IsSqrtPrimeLePred2 : Prop :=
  ∀ (A : MatrixLinearNs110) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v →
    dist (A.primeDef_126 P y) w ≤ e →
    convexMeasureDef_34 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def IsCoreArithmeticEqPred1620 : Prop :=
  IsLogLePred46 ∧ IsCoreArithmeticLePred150 ∧ IsCoreArithmeticLePred34 ∧ IsCoreArithmeticLePred78 ∧
    IsLogPrimeCardExistsPred8 ∧ IsLogPrimeCardExistsPred ∧ IsLogPrimeCardExistsPred10 ∧ IsPrimeLePred124 ∧ IsPrimeLePred ∧
    IsLogPrimeCardExistsPred4 ∧ IsSqrtAbsLePred ∧ SqrtStruct ∧ SqrtStruct2 ∧
    IsSqrtPrimeLePred2

end ExplicitBounds.CoreArithmeticNs2860
