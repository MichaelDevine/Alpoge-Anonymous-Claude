import Proofs.ConvexMeasure.CoreArithmeticNs3278ConvexMeasureLePart2
import Proofs.CoreArithmetic.ExplicitBoundsPrimeSumNe
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1672
import Proofs.CombinatoricsGraph.ExplicitBoundsCombinatoricsGraphLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

structure CombinatoricsGraphNs232 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.IsLogLePred30 c₀
  val_fld_6034 : ExplicitBounds.LogStruct44 n b C c₀ J t
  ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  val_fld_4452 : ConvexMeasureNs1294 d b C J t (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred t) (t ^ b)) ζ
  coreArithmeticDef_1396 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    MatrixLinearNs1650.CoreArithmeticWindowsNs.ConvexMeasureNs1612 (IsConvexMeasureLePred t) (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred t) (t ^ b)) (IsConvexMeasureLePred94 b t) (ζ' P) (ζ P)

def CombinatoricsGraphNs232.Λ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) : Finset ℝ := core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred W.t) (W.t ^ W.b)

def IsPrimeExistsPred92 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimeStruct70 d W.c₀ W.b W.C W.J W.t (ackermannBound W.t W.Λ) W.ζ j z (MatrixLinearNs370.expDef z 0) y schemes_curves_prop_lem_1272 err

def IsCoreArithmeticLePred208 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n),
  ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ ackermannBound W.t W.Λ ∧ ackermannBound W.t W.Λ ≤ MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * ackermannBound W.t W.Λ ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ≤ 2 / 5 * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2

namespace CombinatoricsGraphNs232
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n)
def coreArithmeticDef_2088 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def coreArithmeticDef_2040 : ℝ := 3 / √W.t
def coreArithmeticDef_1596 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def coreArithmeticDef_974 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def coreArithmeticDef_2188 : ℝ := √(2 * n) * IsConvexMeasureLePred W.t * (IsConvexMeasureLePred94 W.b W.t : ℝ)
def cardDef_92 (k : ℕ) (s : ℝ) : ℝ := IsConvexMeasureLePred W.t * (n * ackermannBound W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (IsConvexMeasureLePred94 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end CombinatoricsGraphNs232

def IsPrimeCardExistsPred18 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y W.coreArithmeticDef_2088 ∧ d.D y ≤ (1 + W.coreArithmeticDef_2040) * ((j : ℕ) + 1) * ackermannBound W.t W.Λ * z + W.coreArithmeticDef_1596 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ ExplicitBounds.primeDef_146 W.J, P ∉ B → ∃ E, ExplicitBounds.ConvexMeasureNs634 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.primeDef_126 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.coreArithmeticDef_974
def IsCoreArithmeticEqPred1388 : Prop := IsPrimeExistsPred92 → IsPrimeCardExistsPred18

def IsSumNePred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n),
  (∀ P ∈ ExplicitBounds.primeDef_146 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    IsPolynomialRingsEqPred228 (W.ζ P) (ackermannBound W.t W.Λ) α γ a k (W.cardDef_92 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.cardDef_92 k s ∧ W.cardDef_92 k s ≤ n * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def IsCoreArithmeticEqPred1096 : Prop := ExplicitBounds.IsPrimeSumNePred2 → IsSumNePred8

def IsSumZmodLePred2 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n), ∀ P ∈ ExplicitBounds.primeDef_146 W.J,
  ZmodZmodStruct (W.ζ P) (ackermannBound W.t W.Λ) (IsPrimeSumMemPred W.t W.Λ) (IsConvexMeasureLePred94 W.b W.t) ∧
  MatrixLinearNs1650.PolynomialRingsNs34 (W.ζ' P) (MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.coreArithmeticDef_2188 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    MatrixLinearNs1134 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def IsCardExistsPred56 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ExplicitBounds.CoreArithmeticNs1672 d n, ExplicitBounds.CardStruct30 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.schemesCurvesDef_788 = W.c₀ ∧ S.IsAbsExistsPred204 = W.ζ ∧ S.prime_eq_fld = W.ζ'

def IsCoreArithmeticEqPred2386 : Prop := ExplicitBounds.IsLogPrimeCardLePred → IsPrimeCardExistsPred18 → IsSumNePred8 → IsSumZmodLePred2 → IsCoreArithmeticLePred208 → IsCardExistsPred56

end Arithmetic2.E.CoreArithmeticNs3278
