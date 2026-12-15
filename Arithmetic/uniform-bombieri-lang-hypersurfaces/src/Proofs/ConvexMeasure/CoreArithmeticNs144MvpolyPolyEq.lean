import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4 IsCompactAbsExistsPred)

variable {n : ℕ}

def mvpoly_poly_eq_lem_28 (v a : Space2 n) : ℂ := ∑ j, v j * conj (a j)

def diffDerivDef (f : Space2 n → ℝ) (y v : Space2 n) : ℂ := derivDef_8 (fun z => (f z : ℂ)) y v

def deriv_sum_eq_lem_42 (g : Space2 n → ℂ) (y : Space2 n) : Space2 n := fun j => derivDef_32 g y (convexMeasureDef_898 j)

def sumDef_526 (a : Space2 n → Space2 n) (y : Space2 n) : ℂ := ∑ j, derivDef_8 (fun z => a z j) y (convexMeasureDef_898 j)

def IsCombinatoricsGraphEqPred20 (O : Set (Space2 n)) (τ : Space2 n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def IsIntegralEqPred4 (O : Set (Space2 n)) (α : Space2 n → Space2 n) (γ : Fin n → Fin n → Space2 n → ℂ) : Prop :=
  ∀ θ, IsSuppSubsetPred4 O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k))

def IsSumIntegralEqPred (O : Set (Space2 n)) (a : Space2 n → Space2 n) (b : Space2 n → ℂ) : Prop :=
  ∀ θ, IsSuppSubsetPred4 O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * derivDef_8 θ y (convexMeasureDef_898 j)

def IsIntegrableIntegralEqPred (O : Set (Space2 n)) (u : Space2 n → ℂ) (v : Space2 n → Space2 n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, IsSuppSubsetPred4 O θ → ∀ j, ∫ y in O, u y * derivDef_32 θ y (convexMeasureDef_898 j) = -∫ y in O, v y j * θ y

def defect (τ φ : Space2 n → ℝ) (y a : Space2 n) (b : ℂ) : ℝ :=
  (τ y * derivDef_60 φ y a - derivDef_60 τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (diffDerivDef τ y a)).re

def coeffAbsSumDef (a z : Space2 (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def IsCoreArithmeticEqPred10 (a : Space2 (n + 1)) (η : Space2 n) : Space2 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure DiffSumStruct : Prop where
  coords : ∀ (n : ℕ) (g : Space2 n → ℂ) (y v : Space2 n),
    derivDef_8 g y v = ∑ j, v j * derivDef_8 g y (convexMeasureDef_898 j) ∧ derivDef_32 g y v = mvpoly_poly_eq_lem_28 (deriv_sum_eq_lem_42 g y) v
  star : ∀ (n : ℕ) (g : Space2 n → ℂ) (y v : Space2 n),
    derivDef_8 (fun z => conj (g z)) y v = conj (derivDef_32 g y v) ∧ derivDef_32 (fun z => conj (g z)) y v = conj (derivDef_8 g y v)
  ring : ∀ (n : ℕ) (f g : Space2 n → ℂ) (y v : Space2 n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    derivDef_8 (fun z => f z + g z) y v = derivDef_8 f y v + derivDef_8 g y v ∧ derivDef_32 (fun z => f z + g z) y v = derivDef_32 f y v + derivDef_32 g y v ∧
    derivDef_8 (fun z => f z - g z) y v = derivDef_8 f y v - derivDef_8 g y v ∧ derivDef_32 (fun z => f z - g z) y v = derivDef_32 f y v - derivDef_32 g y v ∧
    derivDef_8 (fun z => f z * g z) y v = f y * derivDef_8 g y v + derivDef_8 f y v * g y ∧
    derivDef_32 (fun z => f z * g z) y v = f y * derivDef_32 g y v + derivDef_32 f y v * g y
  artin_galois_prop_lem_1672 : ∀ (n : ℕ) (g : Space2 n → ℂ) (y : Space2 n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ deriv_sum_eq_lem_42 g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : Space2 n → ℂ) (y v : Space2 n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → derivDef_32 (fun z => h (l z)) y v = derivDef_32 h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : Space2 n → ℝ) (y v : Space2 n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → diffDerivDef (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * diffDerivDef f y v
  bound : ∀ (n : ℕ) (f : Space2 n → ℝ) (y v a : Space2 n), ‖diffDerivDef f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖mvpoly_poly_eq_lem_28 v a‖ ^ 2 ≤ matrixNormSumDef v * matrixNormSumDef a ∧ ‖v‖ ^ 2 ≤ matrixNormSumDef v ∧ matrixNormSumDef v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : Space2 n → ℂ) (y v : Space2 n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => derivDef_8 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => derivDef_32 g z v) y

structure PolynomialRingsNs544 : Prop where
  prop_fld_200 : ∀ (n : ℕ) (f g : Space2 n → ℝ) (c : ℝ) (y v : Space2 n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    derivDef_60 (fun z => f z + g z) y v = derivDef_60 f y v + derivDef_60 g y v ∧ derivDef_60 (fun z => f z - g z) y v = derivDef_60 f y v - derivDef_60 g y v ∧
    derivDef_60 (fun z => c * f z) y v = c * derivDef_60 f y v ∧ derivDef_60 (fun _ => c) y v = 0 ∧
    derivDef_60 (fun z => f z * g z) y v = f y * derivDef_60 g y v + derivDef_60 f y v * g y + 2 * (diffDerivDef f y v * conj (diffDerivDef g y v)).re
  prop_fld_138 : ∀ (n : ℕ) (f g : Space2 n → ℝ) (y v : Space2 n),
    |derivDef_60 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → derivDef_60 f y v = derivDef_60 g y v)
  symm : ∀ (n : ℕ) (g : Space2 n → ℂ) (y u v : Space2 n), ContDiffAt ℝ 2 g y →
    derivDef_32 (fun z => derivDef_32 g z u) y v = derivDef_32 (fun z => derivDef_32 g z v) y u
  parts : ∀ (n : ℕ) (O : Set (Space2 n)) (g θ : Space2 n → ℂ) (v : Space2 n), IsOpen O → ContDiffOn ℝ ∞ g O → IsSuppSubsetPred4 O θ →
    IsSuppSubsetPred4 O (fun z => g z * θ z) ∧ IsSuppSubsetPred4 O (fun z => conj (θ z)) ∧ IsSuppSubsetPred4 O (fun z => derivDef_8 θ z v) ∧
    IsSuppSubsetPred4 O (fun z => derivDef_32 θ z v) ∧ ∫ y in O, g y * derivDef_8 θ y v = -∫ y in O, derivDef_8 g y v * θ y ∧
    ∫ y in O, g y * derivDef_32 θ y v = -∫ y in O, derivDef_32 g y v * θ y
  sum_mem_lem_1642 : ∀ (n k : ℕ) (t : Fin k → Space2 n → ℝ) (φ : Space2 n → ℝ) (y a : Space2 n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → defect (∑ i, t i) φ y a b = ∑ i, defect (t i) φ y a b
  prop_fld_568 : ∀ (n : ℕ) (τ τ' φ φ' : Space2 n → ℝ) (y a : Space2 n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → defect τ φ y a b = defect τ' φ' y a b) ∧ (y ∉ tsupport τ → defect τ φ y a b = 0)

def IsIntegrableExpNormNeZeroPred : Prop := ∀ (n : ℕ) (φ τ : Space2 n → ℝ) (α : Space2 n → Space2 n) (b : Space2 n → ℂ)
  (γ : Fin n → Fin n → Space2 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → IsIntegralEqPred4 univ α γ → IsSumIntegralEqPred univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => defect τ φ y (α y) (b y)) ∧ ∫ y, defect τ φ y (α y) (b y) ≤ 0

def IsIntegrableExpIntegralLePred : Prop := ∀ (n : ℕ) (O : Set (Space2 n)) (φ τ : Space2 n → ℝ) (α : Space2 n → Space2 n) (b : Space2 n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → IsCombinatoricsGraphEqPred20 O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  IsIntegralEqPred4 O α 0 → IsSumIntegralEqPred O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => defect τ φ y (α y) (b y)) O ∧ ∫ y in O, defect τ φ y (α y) (b y) ≤ 0

def IsSumExistsPred6 : Prop := ∀ (n : ℕ) (B : Set (Space2 n)) (τ : Space2 n → ℝ), IsOpen B → IsCombinatoricsGraphEqPred20 B τ →
  ∃ (k : ℕ) (O : Fin k → Set (Space2 n)) (t : Fin k → Space2 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ IsCombinatoricsGraphEqPred20 (O i) (t i)) ∧ τ = ∑ i, t i

def CoreArithmeticNs2462 : Prop := ∀ (n : ℕ) (B Q : Set (Space2 n)), IsCompactAbsExistsPred B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (Space2 n)) (κ : Space2 n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ derivDef_60 κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, matrixNormSumDef v ≤ derivDef_60 κ y v

def IsCompactExpExistsPred : Prop := ∀ (n : ℕ) (B Q : Set (Space2 n)) (τ : Space2 n → ℝ), IsCompactAbsExistsPred B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (Space2 n)) (τ' : Space2 n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ IsCombinatoricsGraphEqPred20 W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : Space2 n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ derivDef_60 κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, derivDef_60 τ' y v ≤ τ' y * derivDef_60 κ y v + ε * matrixNormSumDef v

def ArtinGaloisNs2524 : Prop := ∀ (n : ℕ) (s : Space2 n → ℝ) (y v : Space2 n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + derivDef_60 s y v →
    L + derivDef_60 s y v ≤ (3 - s y - Real.exp (s y)) * L - derivDef_60 (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖diffDerivDef (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def IsDerivLogNormLePred : Prop := ∀ (n : ℕ) (y : Space2 n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : Space2 n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + matrixNormSumDef (G z))) y ∧ ∀ v, 0 ≤ derivDef_60 (fun z => Real.log (δ + matrixNormSumDef (G z))) y v) ∧
  ∀ l : Space2 n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    derivDef_60 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def CutOutInWeight : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖derivDef_32 h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def IsMvpolyPolyCompactExistsPred : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (Space2 n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, IsCompactAbsExistsPred (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def IsLogExistsPred52 : Prop := ∀ (n : ℕ) (a : Space2 (n + 1)),
  (∀ z, AnalyticAt ℂ (coeffAbsSumDef a) z ∧ ‖coeffAbsSumDef a z‖ ^ 2 ≤ (1 + matrixNormSumDef a) * (1 + matrixNormSumDef z) ∧ (coeffAbsSumDef a z = 0 ↔ IsCoreArithmeticEqPred10 a (Fin.tail z) = z) ∧
    matrixNormSumDef z = ‖z 0‖ ^ 2 + matrixNormSumDef (Fin.tail z : Space2 n)) ∧ Differentiable ℂ (IsCoreArithmeticEqPred10 a) ∧
  ∀ (G : Space2 n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖coeffAbsSumDef a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def IsLogExpNormLePred : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def MatrixLinearMapsNs2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → Space2 n)) (a : Y → Space2 n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → Space2 n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, mvpoly_poly_eq_lem_28 (α x) (t x) ∂μ = 0) ∧
    ∫ x, matrixNormSumDef (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, matrixNormSumDef (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → Space2 n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, mvpoly_poly_eq_lem_28 (v x) (t x) ∂μ = 0) →
      ∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂μ = ∫ x, mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x) ∂μ

def MatrixLinearStruct374 : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def PlaquetteModels : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end Arithmetic2.MilnorWood.CoreArithmeticNs144
