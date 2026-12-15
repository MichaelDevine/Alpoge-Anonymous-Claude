module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

section SchemesCurvesNs116
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (R : ConvexMeasureNs2052) (lam : ℕ → ℕ)

structure ConvexMeasureNs1540 (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.ConvexMeasureReductionNs2 (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev convexMeasureDef_686 (A : MatrixLinearNs110) := TensorLiouvilleNs162 R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def CoreArithmeticNs42 (y : ℕ → A.M.F) (x : convexMeasureDef_686 R lam A) : Prop := ConvexMeasureNs1540 d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def ConvexMeasureCalculusNs (a : ℝ≥0) : Set (convexMeasureDef_686 R lam A) :=
  {x | ∃ y, CoreArithmeticNs42 d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌈(a : ℝ) * lam i⌉₊}
def ArtinGaloisNs2378 : Set (convexMeasureDef_686 R lam A) := {x | ∃ y, CoreArithmeticNs42 d R lam y x} ∩ closure (⋃ a, ConvexMeasureCalculusNs d R lam a)
noncomputable def IsPrimeAbsExistsPred2 (x : convexMeasureDef_686 R lam A) : ℝ :=
  sInf {r | ∃ y, CoreArithmeticNs42 d R lam y x ∧ r = tendstoDef_26 R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def IsPrimeExistsPred196 (x : convexMeasureDef_686 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, CoreArithmeticNs42 d R lam y x ∧ (fun p => dist (A.primeDef_126 p.2 (y p.1)) (w p)) =o[R.primeDef_32] fun p => (lam p.1 : ℝ)
end SchemesCurvesNs116

structure ConvexMeasureNs30 (R : ConvexMeasureNs2052) where
  A : MatrixLinearNs110
  d : ConvexMeasureNs62 A
  c₀ : ℝ
  hA : d.IsLogLePred30 c₀
  lam : ℕ → ℕ
  tendsto_eventually_lem_44 : Tendsto lam atTop atTop
  convex_measure_le_lem_2478 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  exp_le_lem_62 : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  val_fld_4552 : 0 < κ
  abs_ne_zero_lem_140 : ℕ → ℝ
  val_fld_6636 : ℕ → ℝ
  tendsto_eq_fld_2 : Tendsto (fun i => abs_ne_zero_lem_140 i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  tendsto_eq_fld : Tendsto (fun i => val_fld_6636 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (A.res p.2) R.n
  convex_measure_prop_lem_1608 : ∀ᶠ p in R.primeDef_32, ZmodZmodStruct (ζ p) (abs_ne_zero_lem_140 p.1) (val_fld_6636 p.1) (lam p.1)
  polynomialRingsDef_430 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.primeDef_32, IsPolynomialRingsEqPred228 (ζ p) (abs_ne_zero_lem_140 p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.ConvexMeasureNs764 z → ∀ j : Fin R.n, ∃ (L : convexMeasureDef_416) (y : ℕ → A.M.F) (E : _), R.ConvexMeasureNs40 L z ∧ ConvexMeasureNs1540 d R lam y ∧
    tendstoDef_26 R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.matrix_linear_le_lem_4 z ∧ R.ConvexMeasureNs1482 (fun _ : Unit => L) E ∧
    (fun p => dist (A.primeDef_126 p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32] fun p => (lam p.1 : ℝ)

end PlacedTensorLiouville.Heights
