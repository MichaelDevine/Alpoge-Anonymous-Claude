module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1174IntegrablePrimeEq
import Proofs.ConvexMeasure.ConvexMeasureNs1174ConvexMeasureNePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1174IntegralExistsMeasurablePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime]
theorem convex_measure_prop_lem_150 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (ConvexMeasureNs884.const (p := p) l).integralDef_32 m =
      (ConvexMeasureNs884.const (p := p) l).integralDef_32 m') : m = m' :=
  ConvexMeasureNs1174.convex_measure_prop_lem_150 h h' e
theorem abs_ne_zero_lem_84 (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬IsPrimeAbsZmodEqZeroPred p m l}.Countable :=
  ConvexMeasureNs1174.abs_ne_zero_lem_84 m
theorem convex_measure_prop_lem_1100 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p m l) (γ : ConvexMeasureNs884 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((ConvexMeasureNs884.const l).add (γ.smul ε)).integralDef_32 m +
      ((ConvexMeasureNs884.const l).convexMeasureDef_20 (γ.smul ε)).integralDef_32 m -
      2 * (ConvexMeasureNs884.const (p := p) l).integralDef_32 m) / ε) (𝓝[>] 0) (𝓝 0) :=
  ConvexMeasureNs1174.convex_measure_prop_lem_1100 m h hl γ
theorem convex_measure_prop_lem_746 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : ConvexMeasureNs884 (p := p) → ConvexMeasureNs884 (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.convexMeasureDef_20 γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((ConvexMeasureNs884.const l).primePrimeDef_36.add (ConvexMeasureNs884.const l).primeDef_106) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => ConvexMeasureNs1174.Closed2.polynomial_rings_prop_of_mvpoly_poly_lem_470 ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end PlacedTensorLiouville.MatrixLinearNs370
