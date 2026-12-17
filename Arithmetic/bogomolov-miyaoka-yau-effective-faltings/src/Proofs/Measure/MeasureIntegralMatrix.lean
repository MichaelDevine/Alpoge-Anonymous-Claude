import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

def aux_sym_1914 {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

section AuxNs5246
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def aux_sym_3547 (f : E → ℝ) (y v : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ f) y v v + fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)) / 4

def aux_sym_310 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v - I * fderiv ℝ g y (I • v)) / 2

def aux_sym_1609 (g : E → ℂ) (y v : E) : ℂ := (fderiv ℝ g y v + I * fderiv ℝ g y (I • v)) / 2

def AuxNs4801 (Ω : Set E) (w : E → ℝ) : Prop :=
  UpperSemicontinuousOn w Ω ∧ ∀ y ∈ Ω, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ w z

def complexDistDef_23 (Ω : Set E) (w : E → ℝ) : Prop := AuxNs4801 Ω w ∧ ∀ y v : E,
  (∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) → w y ≤ Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1

def auxDef_12526 (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → ∀ v, 0 ≤ aux_sym_3547 ψ y v

def compactDef_5 (Ω : Set E) : Prop := IsOpen Ω ∧ ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ Ω ∧
  (∀ y ∈ Ω, ∀ v, 0 ≤ aux_sym_3547 ρ y v) ∧ ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}

end AuxNs5246

abbrev AuxStruct22 (n : ℕ) : Type := Fin n → ℂ

variable {n : ℕ}

def aux_decl_1015 (j : Fin n) : AuxStruct22 n := Pi.single j 1

def sumDef_164 (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : ℝ := ∑ j, aux_sym_3547 f y (aux_decl_1015 j)

def matrixDetComplexDef_14 (c : ℝ) (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 → (n : ℝ) ≤ ∑ j, aux_sym_3547 f y (M j)

def auxDef_2736 (Ω : Set (AuxStruct22 n)) (c : ℝ) (w : AuxStruct22 n → ℝ) : Prop :=
  ∀ y ∈ Ω, ∀ ψ : AuxStruct22 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → matrixDetComplexDef_14 c ψ y

def AuxNs1583 (ρ : AuxStruct22 n → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ (∀ ζ, 0 ≤ ρ ζ) ∧ tsupport ρ ⊆ ball 0 1 ∧
  ∫ ζ, ρ ζ = 1 ∧ ∀ (c : ℂ) (ζ : AuxStruct22 n), ‖c‖ = 1 → ρ (c • ζ) = ρ ζ

def aux_sym_3757 (ρ : AuxStruct22 n → ℝ) (s : ℝ) (w : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : ℝ := ∫ ζ, ρ ζ * w (y + s • ζ)

def aux_sym_127 (Ω : Set (AuxStruct22 n)) (f w : AuxStruct22 n → ℝ) : ENNReal := ∫⁻ y in Ω, ENNReal.ofReal (f y * Real.exp (-w y))

def auxDef_8083 (Ω : Set (AuxStruct22 n)) (θ : AuxStruct22 n → ℂ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω

def matrixComplexAnalyticDef_2 : Prop :=
  (∀ (n : ℕ) (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n), ContDiffAt ℝ 2 f y → ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
    ∀ v, aux_sym_3547 f y v = (star v ⬝ᵥ H.mulVec v).re) ∧
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E), ContDiffAt ℝ 2 f (g y) → AnalyticAt ℂ g y →
      aux_sym_3547 (f ∘ g) y v = aux_sym_3547 f (g y) (fderiv ℂ g y v)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ) (f : E → ℝ) (y v : E), ContDiffAt ℝ 2 f y →
    ContDiffAt ℝ 2 χ (f y) → aux_sym_3547 (χ ∘ f) y v =
      deriv χ (f y) * aux_sym_3547 f y v + deriv (deriv χ) (f y) * ‖aux_sym_310 (fun z => (f z : ℂ)) y v‖ ^ 2) ∧
  ∀ (n : ℕ) (y v : AuxStruct22 n), aux_sym_3547 aux_sym_1914 y v = aux_sym_1914 v ∧ aux_sym_310 (fun z => (aux_sym_1914 z : ℂ)) y v = star y ⬝ᵥ v

def integralComplexDistDef : Prop :=
  (∀ u : ℂ → ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) → Real.circleAverage u 0 1 - u 0 =
    ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * aux_sym_3547 u z 1) ∧
  ∀ g : ℂ → ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z) →
    ∫ z in ball (0 : ℂ) 1, aux_sym_1609 g z 1 = Real.pi * Real.circleAverage (fun z => g z * z) 0 1

def AuxNs2591 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)), IsOpen Ω →
  (∀ h : AuxStruct22 n → ℂ, DifferentiableOn ℂ h Ω → AnalyticOnNhd ℂ h Ω ∧ ∀ y s, 0 < s → ball y s ⊆ Ω →
    ENNReal.ofReal (‖h y‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h z‖ ^ 2)) ∧
  ∀ h : ℕ → AuxStruct22 n → ℂ, (∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧
    ∀ z ∈ ball y s, ‖h k z‖ ≤ b) → ∃ (g : AuxStruct22 n → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn (fun k => h (σ k)) g atTop Ω

def auxDef_10703 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (w : AuxStruct22 n → ℝ), IsOpen Ω → AuxNs4801 Ω w →
  (auxDef_12526 Ω w ↔ complexDistDef_23 Ω w)

def AuxNs1989 : Prop := ∀ n : ℕ, (∃ ρ : AuxStruct22 n → ℝ, AuxNs1583 ρ) ∧ ∀ (Ω : Set (AuxStruct22 n)) (w ρ : AuxStruct22 n → ℝ),
  IsOpen Ω → complexDistDef_23 Ω w → AuxNs1583 ρ → (∀ y ∈ Ω, Tendsto (fun s => aux_sym_3757 ρ s w y) (𝓝[>] 0) (𝓝 (w y))) ∧
    ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → ContDiffAt ℝ ∞ (aux_sym_3757 ρ s w) y ∧ w y ≤ aux_sym_3757 ρ s w y ∧
      ∀ v, 0 ≤ aux_sym_3547 (aux_sym_3757 ρ s w) y v

def AuxNs1764 : Prop := ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ),
  UpperSemicontinuousOn w (closedBall 0 1) → (∀ y ∈ closedBall 0 1, b ≤ w y) →
  (∀ y ∈ ball 0 1, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) →
  w 0 ≤ ⨍ y in ball 0 1, w y

def distDef_17 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (w ρ : AuxStruct22 n → ℝ) (c : ℝ), IsOpen Ω → AuxNs4801 Ω w →
  auxDef_2736 Ω c w → AuxNs1583 ρ → ∀ s > 0, ∀ y, closedBall y s ⊆ Ω → matrixDetComplexDef_14 c (aux_sym_3757 ρ s w) y

def auxDef_13229 : Prop := ∀ (n : ℕ) (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (c : ℝ), 0 < c → ContDiffAt ℝ 2 f y →
  matrixDetComplexDef_14 c f y → (∀ v, 0 ≤ aux_sym_3547 f y v ∧ aux_sym_3547 f y v ≤ sumDef_164 f y * aux_sym_1914 v) ∧
    ∀ Λ, sumDef_164 f y ≤ Λ → ∀ v, c / Λ ^ (n - 1) * aux_sym_1914 v ≤ aux_sym_3547 f y v

def auxDef_11488 : Prop := ∀ (n : ℕ) (y₀ : AuxStruct22 n) (r b : ℝ) (w ρ : AuxStruct22 n → ℝ), 0 < r → complexDistDef_23 (ball y₀ r) w →
  (∀ y ∈ ball y₀ r, |w y| ≤ b) → AuxNs1583 ρ → ∃ Λ, volume {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    aux_sym_3757 ρ s w y ≤ w y + Λ * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), sumDef_164 (aux_sym_3757 ρ s w) z ≤ Λ} ≠ 0

def distNnrealDef_6 : Prop := ∀ n : ℕ, ∃ κ > 0, ∃ C : NNReal, ∀ k : AuxStruct22 n → ℝ, complexDistDef_23 (ball 0 4) k →
  (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 → aux_sym_127 (ball 0 1) 1 k ≤ C

def integralComplexNormDef_6 : Prop := ∀ (n : ℕ) (φ : AuxStruct22 n → ℝ) (α : Fin n → AuxStruct22 n → ℂ), ContDiff ℝ ∞ φ →
  (∀ j, auxDef_8083 univ (α j)) → ∫ y, aux_sym_3547 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖aux_sym_1609 (α k) y (aux_decl_1015 j) - aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) / 2) * Real.exp (-φ y)

def integralComplexNormDef : Prop := ∀ (n : ℕ) (φ : AuxStruct22 n → ℝ) (α : Fin n → AuxStruct22 n → ℂ) (β : AuxStruct22 n → ℂ)
  (γ : Fin n → Fin n → AuxStruct22 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → (∀ j, MemLp (α j) 2) → MemLp β 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α j y = 0 ∧ ∀ k, γ j k y = 0) →
  (∀ θ, auxDef_8083 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * aux_sym_310 θ y (aux_decl_1015 j) ∧ ∀ j k,
    ∫ y, γ j k y * θ y = -∫ y, (α k y * aux_sym_1609 θ y (aux_decl_1015 j) - α j y * aux_sym_1609 θ y (aux_decl_1015 k))) →
  ∫ y, aux_sym_3547 φ y (fun j => α j y) * Real.exp (-φ y) ≤
    ∫ y, (‖β y - ∑ j, aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) *
      Real.exp (-φ y)

def measureIntegralComplexDef_2 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (u : AuxStruct22 n → ℂ), IsOpen Ω → LocallyIntegrableOn u Ω →
  (∀ θ, auxDef_8083 Ω θ → ∀ j, ∫ y in Ω, u y * aux_sym_1609 θ y (aux_decl_1015 j) = 0) →
    ∃ h, DifferentiableOn ℂ h Ω ∧ u =ᵐ[volume.restrict Ω] h

def AuxNs4074 (Ω : Set (AuxStruct22 n)) (g : AuxStruct22 n → ℂ) (F φ : AuxStruct22 n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn F Ω ∧
    ∀ y ∈ Ω, 0 ≤ F y ∧ ∀ v, 0 ≤ aux_sym_3547 φ y v ∧ ‖aux_sym_1609 g y v‖ ^ 2 ≤ F y * aux_sym_3547 φ y v

def complexDerivEventuallyDef_4 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (g : AuxStruct22 n → ℂ) (F φ₀ φ ψ : AuxStruct22 n → ℝ), IsOpen Ω →
  AuxNs4074 Ω g F φ₀ → ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ ψ Ω →
  (∀ y ∈ Ω, ∀ v, aux_sym_3547 φ₀ y v + 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j)) * aux_sym_1914 v ≤ aux_sym_3547 φ y v) →
  (∃ (η : ℕ → AuxStruct22 n → ℝ) (b : ℝ), (∀ k, auxDef_8083 Ω fun z => (η k z : ℂ)) ∧ (∀ k z, η k z ∈ Icc (0 : ℝ) 1) ∧
    ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧ ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1) →
  aux_sym_127 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) < ⊤ → aux_sym_127 Ω (fun y => aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) (φ - ψ) < ⊤ →
  ∃ h, DifferentiableOn ℂ h Ω ∧ aux_sym_127 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) ≤ 2 * aux_sym_127 Ω F (φ - 2 • ψ)

def complexDerivCompactDef_2 : Prop := ∀ (n : ℕ) (Ω Q : Set (AuxStruct22 n)) (g : AuxStruct22 n → ℂ) (F φ : AuxStruct22 n → ℝ),
  compactDef_5 Ω → IsCompact Q → Q ⊆ Ω → AuxNs4074 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h (interior Q) ∧ aux_sym_127 (interior Q) (fun y => ‖g y - h y‖ ^ 2) φ ≤ 2 * aux_sym_127 Ω F φ

def complexDerivNormDef_11 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (g : AuxStruct22 n → ℂ) (F φ w : AuxStruct22 n → ℝ),
  compactDef_5 Ω → complexDistDef_23 Ω w → AuxNs4074 Ω g F φ →
    ∃ h, DifferentiableOn ℂ h Ω ∧ aux_sym_127 Ω (fun y => ‖g y - h y‖ ^ 2) (w + φ) ≤ 2 * aux_sym_127 Ω F (w + φ)

def complexDistNormDef_12 : Prop := ∀ n : ℕ, ∃ C, ∀ (v : AuxStruct22 n → ℝ) (Λ : ℝ), ContDiffOn ℝ ∞ v (ball 0 3) →
  (∀ y ∈ ball 0 3, ∀ u, |aux_sym_3547 v y u| ≤ Λ * aux_sym_1914 u) → ∃ P : AuxStruct22 n → ℂ, ContDiffOn ℝ ∞ P (ball 0 1) ∧
    ∀ y ∈ ball (0 : AuxStruct22 n) 1, |(P y).re - v y| ≤ C * Λ * ‖y‖ ^ 2 ∧ ∀ u, ‖aux_sym_1609 P y u‖ ≤ C * Λ * ‖y‖ * ‖u‖

def complexDerivDistDef_2 : Prop := ∀ (n : ℕ) (l Λ : ℝ), 0 < n → 0 < l → ∃ C, ∀ R ≥ (3 : ℝ), ∀ v : AuxStruct22 n → ℝ,
  ContDiffOn ℝ ∞ v (ball 0 R) → (∀ y ∈ ball 0 R, ∀ u, l * aux_sym_1914 u ≤ aux_sym_3547 v y u ∧ aux_sym_3547 v y u ≤ Λ * aux_sym_1914 u) →
    ∃ h : AuxStruct22 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ aux_sym_127 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
      ∀ y ∈ ball (0 : AuxStruct22 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2)

def measureEventuallyNhdsDef : Prop := ∀ (n : ℕ) (G : Set (AuxStruct22 n)), volume G ≠ 0 → ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∃ (k : ℕ) (y : Fin k → AuxStruct22 n), c ≤ k * s ^ (2 * n) ∧ (∀ i, y i ∈ G) ∧
    (Pairwise fun i j => Disjoint (ball (y i) s) (ball (y j) s)) ∧
      ∀ i, ∀ z ∈ ball (y i) s, ∃ a ∈ G, dist z a < ε * s

def complexEventuallyFilterDef_7 (U : Set (AuxStruct22 n)) (w ψ : AuxStruct22 n → ℝ) : Prop :=
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (g : Fin k → AuxStruct22 n → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, auxDef_8083 U (g i) ∧ ∃ y ∈ U, ∀ z ∈ tsupport (g i), τ * m * ‖z - y‖ ^ 2 ≤ 1) ∧
    (Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) ∧
      ∀ i, C * aux_sym_127 U (fun y => aux_sym_1914 fun j => aux_sym_1609 (g i) y (aux_decl_1015 j)) ((m : ℝ) • (w + τ • ψ)) <
        ENNReal.ofReal (τ * m) * aux_sym_127 U (fun y => ‖g i y‖ ^ 2) ((m : ℝ) • (w + τ • ψ))

def distDef_11 : Prop := ∀ (n : ℕ) (y₀ : AuxStruct22 n) (r b c : ℝ) (w : AuxStruct22 n → ℝ), 0 < n → 0 < r → 0 < c →
  AuxNs4801 (ball y₀ r) w → (∀ y ∈ ball y₀ r, |w y| ≤ b) → auxDef_2736 (ball y₀ r) c w → complexEventuallyFilterDef_7 (ball y₀ r) w 0

def distDef_21 : Prop := ∀ (n : ℕ) (y₀ : AuxStruct22 n) (r : ℝ) (w ψ : AuxStruct22 n → ℝ), ContDiff ℝ ∞ ψ →
  complexEventuallyFilterDef_7 (ball y₀ r) w 0 → complexEventuallyFilterDef_7 (ball y₀ r) w ψ

end aux_sym_5167.AuxNs5459
