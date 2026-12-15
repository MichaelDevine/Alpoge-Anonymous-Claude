import Proofs.CoreArithmetic.EConvexMeasureNs412Part2
import Proofs.ConvexMeasure.EConvexMeasure52Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def ConvexMeasureNs1988 (S : ConvexMeasureNs412 d n) (Z : σ → convexMeasureDef_52) (p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E p

abbrev IsMvpolyPolyExistsPred66 (A : MatrixLinearNs110) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → towerBound → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def IsConvexMeasureLePred124 (S : ConvexMeasureNs412 d n) (w : IsMvpolyPolyExistsPred66 A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => E α ω) → g • w P E = w P fun α => convex_measure_eq_lem_1760 g (E α)

def IsCoreArithmeticLePred354 (S : ConvexMeasureNs412 d n) (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∀ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E p → dist (A.primeDef_126 P y) (w P E) ≤ e

def MatrixLinearCommNs (S : ConvexMeasureNs412 d n) (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  IsCoreArithmeticLePred354 S Z (fun P E => S.ζ P E a) y e p m

def polynomialRingsDef_1168 (S : ConvexMeasureNs412 d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * matrixMatrixDef_4 σ n S.κ x y * b y

def tac_step_4 (S : ConvexMeasureNs412 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(polynomialRingsDef_1168 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def cardSumDef_10 (S : ConvexMeasureNs412 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.galoisPrimeDef_2) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2)

end Arithmetic2.E.CoreArithmeticNs42
