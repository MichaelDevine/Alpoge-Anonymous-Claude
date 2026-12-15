module

public import Proofs.CoreArithmetic.CoreArithmeticNs908LogSum22

@[expose] public section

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

def IsSqrtPrimeLePred : Prop := ∀ (A : MatrixLinearNs110) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 v → dist (A.primeDef_126 P y) w ≤ e →
  convexMeasureDef_34 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def IsTendstoNeZeroPred2 : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def IsLogSumLePred8 : Prop := ∀ (A : MatrixLinearNs110) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logSumDef_22 A m φ (w.matrix_linear_eq_lem_3254.step a) (w'.matrix_linear_eq_lem_3254.step (a - φ)) ≤ ∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ *
    dist ((A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w'))

def IsLogSqrtSumLePred : Prop := ∀ (A : MatrixLinearNs110) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logSumDef_22 A m φ (w.matrix_linear_eq_lem_3254.step a) (w'.matrix_linear_eq_lem_3254.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ coreArithmeticDef_100 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu_2 ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def MatrixLinearNs126 : Prop := ∀ (A : MatrixLinearNs110) (y : A.M.F) (a : ℤ) (k : ℕ), A.ConvexMeasureReductionNs2 y →
  A.ConvexMeasureReductionNs2 (ConvexMeasureNs1968.convexMeasureDef_708 (a : ℝ) (k : ℝ≥0) y) ∧ A.ConvexMeasureReductionNs2 (ConvexMeasureNs1968.convexMeasureDef_682 (a : ℝ) (k : ℝ≥0) y)

def ConvexMeasureNs670 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 y ρ →
  d.D (ConvexMeasureNs1968.convexMeasureDef_682 (a : ℝ) (k : ℝ≥0) y) + d.D (ConvexMeasureNs1968.convexMeasureDef_708 (a : ℝ) (k : ℝ≥0) y) = d.D y

def CoreArithmeticNs3368 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (ConvexMeasureNs1968.convexMeasureDef_708 (a : ℝ) (k : ℝ≥0) y)

end Arithmetic2.E.CoreArithmeticNs908

namespace Arithmetic2.E.CoreArithmeticNs908

def IsMatrixLinearEqPred1568 : Prop := IsCoreArithmeticLePred400 → CoreArithmeticNs1616
def IsCoreArithmeticEqPred1496 : Prop := PolynomialRingsNs526 → IsCoreArithmeticLePred400 → CoreArithmeticNs1616 → CoreArithmeticNs180
def IsMatrixLinearEqPred1678 : Prop := ArtinGaloisNs1956 → ArtinGaloisNs2232
def IsCoreArithmeticEqPred2668 : Prop := IsAbelianHeightsExistsPred2 → cardSumZmodDef → CombinatoricsGraphNs734
def IsCoreArithmeticEqPred3016 : Prop := CombinatoricsGraphNs734 → IsSqrtPrimeLePred
def IsCoreArithmeticEqPred1254 : Prop := IsTendstoNeZeroPred2 → IsLogSumLePred8 → IsLogSqrtSumLePred

end Arithmetic2.E.CoreArithmeticNs908

