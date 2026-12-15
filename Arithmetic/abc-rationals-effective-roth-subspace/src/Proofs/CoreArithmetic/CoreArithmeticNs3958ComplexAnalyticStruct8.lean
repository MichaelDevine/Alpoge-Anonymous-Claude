import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def ComplexAnalyticStruct8 (S : CoreArithmeticNs1672 d n) (Z : σ → convexMeasureDef_228) (p m : ℝ) : Prop :=
  S.CoreArithmeticNs3990 m fun P => ∃ E, ConvexMeasureNs634 ((P : ℕ) ^ n) Z E p

abbrev primeZmodDef_42 (A : MatrixLinearNs110) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → towerBound → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def IsCoreArithmeticMemPred36 (S : CoreArithmeticNs1672 d n) (w : primeZmodDef_42 A n σ) : Prop :=
  ∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∀ E (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => E α ω) → g • w P E = w P fun α => convex_measure_eq_lem_1760 g (E α)

def CombinatoricsGraphNs180 (S : CoreArithmeticNs1672 d n) (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.CoreArithmeticNs3990 m fun P => ∀ E, ConvexMeasureNs634 ((P : ℕ) ^ n) Z E p → dist (A.primeDef_126 P y) (w P E) ≤ e

def CoreArithmeticNs2784 (S : CoreArithmeticNs1672 d n) (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  CombinatoricsGraphNs180 S Z (fun P E => S.IsAbsExistsPred204 P E a) y e p m

def sumDef_54 (S : CoreArithmeticNs1672 d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * matrixMatrixDef_4 σ n S.κ x y * b y

def coreArithmeticDef_1642 (S : CoreArithmeticNs1672 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(sumDef_54 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def cardSumDef_8 (S : CoreArithmeticNs1672 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.coreArithmeticDef_1112) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.coreArithmeticDef_672) +
    Fintype.card (σ × Fin n) * (2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2)

end ExplicitBounds.CoreArithmeticNs3958
