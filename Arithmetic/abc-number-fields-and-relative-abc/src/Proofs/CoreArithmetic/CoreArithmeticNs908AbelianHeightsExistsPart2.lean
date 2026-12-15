import Proofs.CoreArithmetic.CoreArithmeticNs908LogSum22Part2

section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062
open PlacedTensorLiouville.Heights.ConvexMeasureNs30 (coreArithmeticDef_100)

def IsAbelianHeightsExistsPred2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |IsAbsLePred54 d b - IsAbsLePred54 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def cardSumZmodDef : Prop := ∀ (L : Type) [CoreArithmeticExtendNs4 L] (y : FilteredRingGrading L) (v : ℝ≥0), 0 < v →
  y.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = IsAbsLePred54 (Real.sqrt v) c

def CombinatoricsGraphNs734 : Prop := ∀ (L : Type) [CoreArithmeticExtendNs4 L] (x w : FilteredRingGrading L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  convexMeasureDef_34 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def IsSqrtPrimeLePred : Prop := ∀ (A : MatrixLinearNs110) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v → dist (A.primeDef_126 P y) w ≤ e →
  convexMeasureDef_34 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end Arithmetic2.E.CoreArithmeticNs908

namespace Arithmetic2.E.CoreArithmeticNs908

def IsMatrixLinearEqPred1568 : Prop := IsCoreArithmeticLePred400 → CoreArithmeticNs1616
def IsCoreArithmeticEqPred1496 : Prop := PolynomialRingsNs526 → IsCoreArithmeticLePred400 → CoreArithmeticNs1616 → CoreArithmeticNs180
def IsMatrixLinearEqPred1678 : Prop := ArtinGaloisNs1956 → ArtinGaloisNs2232
def IsCoreArithmeticEqPred2668 : Prop := IsAbelianHeightsExistsPred2 → cardSumZmodDef → CombinatoricsGraphNs734
def IsCoreArithmeticEqPred3016 : Prop := CombinatoricsGraphNs734 → IsSqrtPrimeLePred

end Arithmetic2.E.CoreArithmeticNs908
