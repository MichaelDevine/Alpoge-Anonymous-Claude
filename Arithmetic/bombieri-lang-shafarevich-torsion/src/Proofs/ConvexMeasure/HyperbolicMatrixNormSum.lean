import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

def matrixNormSumDef {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section WittSubspaceWeightsNs4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def derivDef_60 (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def derivDef_8 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def derivDef_32 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def ConvexMeasureNs1542 (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def IsConvexMeasureLePred104 (Ω : Set E) (w : E → ℝ) : Prop := ConvexMeasureNs1542 Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def IsConvexMeasureLePred128 (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ derivDef_60 ψ y v

def IsCompactAbsExistsPred (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ derivDef_60 ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end WittSubspaceWeightsNs4

abbrev Space2 (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def convexMeasureDef_898 (j : Fin n) : Space2 n := Pi.single j 1

def sumDef_464 (f : Space2 n → ℝ) (y : Space2 n) : ℝ := ∑ j, derivDef_60 f y (convexMeasureDef_898 j)

def IsMatrixDetNormLePred2 (c : ℝ) (f : Space2 n → ℝ) (y : Space2 n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, derivDef_60 f y (M j)

def IsConvexMeasureMemPred2 (Ω : Set (Space2 n)) (c : ℝ) (w : Space2 n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : Space2 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → IsMatrixDetNormLePred2 c ψ y

def ConvexMeasureNs466 (ρ : Space2 n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : Space2 n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def integralDef_14 (ρ : Space2 n → ℝ) (s : ℝ) (w : Space2 n → ℝ) (y : Space2 n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def mass_2 (Ω : Set (Space2 n)) (f w : Space2 n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def IsSuppSubsetPred4 (Ω : Set (Space2 n)) (θ : Space2 n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def IsMatrixExistsPred148 : Prop :=
  (∀ (n : ℕ) (f : Space2 n → ℝ) (y : Space2 n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, derivDef_60 f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      derivDef_60 (f ∘ g) y v = derivDef_60 f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → derivDef_60 (χ ∘ f) y v =
      deriv χ (f y) * derivDef_60 f y v + deriv (deriv χ) (f y) * ‖derivDef_8 (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : Space2 n), derivDef_60 matrixNormSumDef y v = matrixNormSumDef v ∧ derivDef_8 (fun z => (matrixNormSumDef z : ℂ)) y v = star y ⬝ᵥ v

def IsLogNormIntegralMemPred : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * derivDef_60 u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, derivDef_32 g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def ConvexMeasureNs814 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)), IsOpen Ω →
  (∀ h : Space2 n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → Space2 n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : Space2 n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def IsConvexMeasureIffPred16 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (w : Space2 n → ℝ), IsOpen Ω → ConvexMeasureNs1542 Ω w →
  (IsConvexMeasureLePred128 Ω w ↔ IsConvexMeasureLePred104 Ω w)

def ConvexMeasureNs608 : Prop := ∀ n : ℕ, (∃ ρ : Space2 n → ℝ, ConvexMeasureNs466 ρ) ∧ ∀ (Ω : Set (Space2 n)) (w ρ : Space2 n → ℝ),
  IsOpen Ω → IsConvexMeasureLePred104 Ω w → ConvexMeasureNs466 ρ → (∀ y ∈ Ω, Tendsto (fun s => integralDef_14 ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (integralDef_14 ρ s w) y ∧ w y ≤ integralDef_14 ρ s w y ∧
      ∀ v, 0 ≤ derivDef_60 (integralDef_14 ρ s w) y v

def TensorLiouvilleNs64 : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def IsConvexMeasureSubsetPred : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (w ρ : Space2 n → ℝ) (c : ℝ), IsOpen Ω → ConvexMeasureNs1542 Ω w →
  IsConvexMeasureMemPred2 Ω c w → ConvexMeasureNs466 ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → IsMatrixDetNormLePred2 c (integralDef_14 ρ s w) y

def IsConvexMeasureLePred142 : Prop := ∀ (n : ℕ) (f : Space2 n → ℝ) (y : Space2 n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  IsMatrixDetNormLePred2 c f y → (∀ v, 0 ≤ derivDef_60 f y v ∧ derivDef_60 f y v ≤ sumDef_464 f y * matrixNormSumDef v) ∧
    ∀ Λ, sumDef_464 f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * matrixNormSumDef v ≤ derivDef_60 f y v

def IsAbsExistsPred316 : Prop := ∀ (n : ℕ) (y₀ : Space2 n) (r b : ℝ) (w ρ : Space2 n → ℝ), 0 < r → IsConvexMeasureLePred104 (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → ConvexMeasureNs466 ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    integralDef_14 ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), sumDef_464 (integralDef_14 ρ s w) z ≤ Λ} ≠ 0

def IsConvexMeasureExistsPred154 : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : Space2 n → ℝ, IsConvexMeasureLePred104 (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → mass_2 (ball 0 1) 1 k ≤ C

def IsExpNormSumLePred : Prop := ∀ (n : ℕ) (φ : Space2 n → ℝ) (α : Fin n → Space2 n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, IsSuppSubsetPred4 univ (α j)) → ∫ y, derivDef_60 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖derivDef_32 (α k) y (convexMeasureDef_898 j) - derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) / 2) * Real.exp (-φ y)

def IsNormSumIntegralEqZeroPred : Prop := ∀ (n : ℕ) (φ : Space2 n → ℝ) (α : Fin n → Space2 n → ℂ) (β : Space2 n → ℂ)
  (γ : Fin n → Fin n → Space2 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, IsSuppSubsetPred4 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * derivDef_8 θ y (convexMeasureDef_898 j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * derivDef_32 θ y (convexMeasureDef_898 j) - α j y * derivDef_32 θ y (convexMeasureDef_898 k))) →
  ∫ y, derivDef_60 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def IsDiffOnDiffIntegrableExistsPred2 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (u : Space2 n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j, ∫ y in Ω, u y * derivDef_32 θ y (convexMeasureDef_898 j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def CoreArithmeticNs2390 (Ω : Set (Space2 n)) (g : Space2 n → ℂ) (F φ : Space2 n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ derivDef_60 φ y v ∧ ‖derivDef_32 g y v‖ ^ 2 ≤ F y * derivDef_60 φ y v

def IsDerivExpNormEventuallyPred : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (g : Space2 n → ℂ) (F φ₀ φ ψ : Space2 n → ℝ), IsOpen Ω →
  CoreArithmeticNs2390 Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, derivDef_60 φ₀ y v + 2 * matrixNormSumDef (fun j => derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j)) * matrixNormSumDef v ≤ derivDef_60 φ y v) →
  (∃ (η : ℕ → Space2 n → ℝ) (b : ℝ), (∀ k, IsSuppSubsetPred4 Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  mass_2 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → mass_2 Ω (fun y => matrixNormSumDef fun j => derivDef_32 g y (convexMeasureDef_898 j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ mass_2 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * mass_2 Ω F (φ - 2 • ψ)

def IsDiffOnDiffCompactExistsPred4 : Prop := ∀ (n : ℕ) (Ω Q : Set (Space2 n)) (g : Space2 n → ℂ) (F φ : Space2 n → ℝ),
  IsCompactAbsExistsPred Ω → IsCompact Q → Q ⊆ Ω → CoreArithmeticNs2390 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ mass_2 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * mass_2 Ω F φ

def IsDiffOnDiffNormExistsPred4 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (g : Space2 n → ℂ) (F φ w : Space2 n → ℝ),
  IsCompactAbsExistsPred Ω → IsConvexMeasureLePred104 Ω w → CoreArithmeticNs2390 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ mass_2 Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * mass_2 Ω F (w + φ)

def IsNormAbsExistsPred18 : Prop := ∀ n : ℕ, ∃ C, ∀ (v : Space2 n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |derivDef_60 v y u| ≤ Λ * matrixNormSumDef u) → ∃ P : Space2 n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : Space2 n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖derivDef_32 P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def IsDiffOnDiffExpExistsPred : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : Space2 n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * matrixNormSumDef u ≤ derivDef_60 v y u ∧ derivDef_60 v y u ≤ Λ * matrixNormSumDef u) →
    ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ mass_2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : Space2 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def IsDisjointEventuallyPred : Prop := ∀ (n : ℕ) (G : Set (Space2 n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → Space2 n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def IsDisjointSuppNormEventuallyPred (U : Set (Space2 n)) (w ψ : Space2 n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → Space2 n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, IsSuppSubsetPred4 U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * mass_2 U (fun y => matrixNormSumDef fun j => derivDef_32 (g i) y (convexMeasureDef_898 j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * mass_2 U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def IsAbsLePred76 : Prop := ∀ (n : ℕ) (y₀ : Space2 n) (r b c : ℝ) (w : Space2 n → ℝ), 0 < n → 0 < r → 0 < c →
  ConvexMeasureNs1542 (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → IsConvexMeasureMemPred2 (ball y₀ r) c w → IsDisjointSuppNormEventuallyPred (ball y₀ r) w 0

def IsConvexMeasureEqPred188 : Prop := ∀ (n : ℕ) (y₀ : Space2 n) (r : ℝ) (w ψ : Space2 n → ℝ), ContDiff ℝ ∞ ψ →
  IsDisjointSuppNormEventuallyPred (ball y₀ r) w 0 → IsDisjointSuppNormEventuallyPred (ball y₀ r) w ψ

end Arithmetic2.Hyperbolic
