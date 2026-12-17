import Proofs.Measure.MeasureComplexFrequently

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace aux_sym_5167.aux_sym_7962.AuxNs289
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083 compactDef_5)

variable {n : ℕ}

def aux_sym_352 (v a : AuxStruct22 n) : ℂ := ∑ j, v j * conj (a j)

def complexDef_197 (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) : ℂ := aux_sym_310 (fun z => (f z : ℂ)) y v

def aux_sym_5438 (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) : AuxStruct22 n := fun j => aux_sym_1609 g y (aux_decl_1015 j)

def complexSumDef_55 (a : AuxStruct22 n → AuxStruct22 n) (y : AuxStruct22 n) : ℂ := ∑ j, aux_sym_310 (fun z => a z j) y (aux_decl_1015 j)

def auxDef_9720 (O : Set (AuxStruct22 n)) (τ : AuxStruct22 n → ℝ) : Prop :=
  ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ tsupport τ ⊆ O ∧ ∀ y, 0 ≤ τ y

def integralComplexDef_12 (O : Set (AuxStruct22 n)) (α : AuxStruct22 n → AuxStruct22 n) (γ : Fin n → Fin n → AuxStruct22 n → ℂ) : Prop :=
  ∀ θ, auxDef_8083 O θ → ∀ j k,
    ∫ y in O, γ j k y * θ y = -∫ y in O, (α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k))

def integralComplexSumDef (O : Set (AuxStruct22 n)) (a : AuxStruct22 n → AuxStruct22 n) (b : AuxStruct22 n → ℂ) : Prop :=
  ∀ θ, auxDef_8083 O θ → ∫ y in O, b y * θ y = -∫ y in O, ∑ j, a y j * aux_sym_310 θ y (aux_decl_1015 j)

def integralComplexDef_6 (O : Set (AuxStruct22 n)) (u : AuxStruct22 n → ℂ) (v : AuxStruct22 n → AuxStruct22 n) : Prop :=
  LocallyIntegrableOn u O ∧ ∀ θ, auxDef_8083 O θ → ∀ j, ∫ y in O, u y * aux_sym_1609 θ y (aux_decl_1015 j) = -∫ y in O, v y j * θ y

def aux_sym_3781 (τ φ : AuxStruct22 n → ℝ) (y a : AuxStruct22 n) (b : ℂ) : ℝ :=
  (τ y * aux_sym_3547 φ y a - aux_sym_3547 τ y a) * Real.exp (-φ y) - τ y * ‖b‖ ^ 2 * Real.exp (φ y) - 2 * (b * conj (complexDef_197 τ y a)).re

def aux_sym_3447 (a z : AuxStruct22 (n + 1)) : ℂ := z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)

def aux_sym_240 (a : AuxStruct22 (n + 1)) (η : AuxStruct22 n) : AuxStruct22 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η

structure ComplexDerivNormStruct : Prop where
  coords : ∀ (n : ℕ) (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n),
    aux_sym_310 g y v = ∑ j, v j * aux_sym_310 g y (aux_decl_1015 j) ∧ aux_sym_1609 g y v = aux_sym_352 (aux_sym_5438 g y) v
  star : ∀ (n : ℕ) (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n),
    aux_sym_310 (fun z => conj (g z)) y v = conj (aux_sym_1609 g y v) ∧ aux_sym_1609 (fun z => conj (g z)) y v = conj (aux_sym_310 g y v)
  ring : ∀ (n : ℕ) (f g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n), DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
    aux_sym_310 (fun z => f z + g z) y v = aux_sym_310 f y v + aux_sym_310 g y v ∧ aux_sym_1609 (fun z => f z + g z) y v = aux_sym_1609 f y v + aux_sym_1609 g y v ∧
    aux_sym_310 (fun z => f z - g z) y v = aux_sym_310 f y v - aux_sym_310 g y v ∧ aux_sym_1609 (fun z => f z - g z) y v = aux_sym_1609 f y v - aux_sym_1609 g y v ∧
    aux_sym_310 (fun z => f z * g z) y v = f y * aux_sym_310 g y v + aux_sym_310 f y v * g y ∧
    aux_sym_1609 (fun z => f z * g z) y v = f y * aux_sym_1609 g y v + aux_sym_1609 f y v * g y
  aux_sym_5811 : ∀ (n : ℕ) (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n), DifferentiableAt ℝ g y → (DifferentiableAt ℂ g y ↔ aux_sym_5438 g y = 0)
  chain : ∀ (n : ℕ) (h : ℂ → ℂ) (l : AuxStruct22 n → ℂ) (y v : AuxStruct22 n), DifferentiableAt ℝ h (l y) →
    DifferentiableAt ℂ l y → aux_sym_1609 (fun z => h (l z)) y v = aux_sym_1609 h (l y) 1 * conj (fderiv ℂ l y v)
  real : ∀ (n : ℕ) (χ : ℝ → ℝ) (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n), DifferentiableAt ℝ f y →
    DifferentiableAt ℝ χ (f y) → complexDef_197 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complexDef_197 f y v
  bound : ∀ (n : ℕ) (f : AuxStruct22 n → ℝ) (y v a : AuxStruct22 n), ‖complexDef_197 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ ∧
    ‖aux_sym_352 v a‖ ^ 2 ≤ aux_sym_1914 v * aux_sym_1914 a ∧ ‖v‖ ^ 2 ≤ aux_sym_1914 v ∧ aux_sym_1914 v ≤ n * ‖v‖ ^ 2
  smooth : ∀ (n : ℕ) (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n), ContDiffAt ℝ ∞ g y →
    ContDiffAt ℝ ∞ (fun z => aux_sym_310 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => aux_sym_1609 g z v) y

structure AuxNs1732 : Prop where
  fld_240 : ∀ (n : ℕ) (f g : AuxStruct22 n → ℝ) (c : ℝ) (y v : AuxStruct22 n), ContDiffAt ℝ 2 f y → ContDiffAt ℝ 2 g y →
    aux_sym_3547 (fun z => f z + g z) y v = aux_sym_3547 f y v + aux_sym_3547 g y v ∧ aux_sym_3547 (fun z => f z - g z) y v = aux_sym_3547 f y v - aux_sym_3547 g y v ∧
    aux_sym_3547 (fun z => c * f z) y v = c * aux_sym_3547 f y v ∧ aux_sym_3547 (fun _ => c) y v = 0 ∧
    aux_sym_3547 (fun z => f z * g z) y v = f y * aux_sym_3547 g y v + aux_sym_3547 f y v * g y + 2 * (complexDef_197 f y v * conj (complexDef_197 g y v)).re
  fld_149 : ∀ (n : ℕ) (f g : AuxStruct22 n → ℝ) (y v : AuxStruct22 n),
    |aux_sym_3547 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 ∧ (f =ᶠ[𝓝 y] g → aux_sym_3547 f y v = aux_sym_3547 g y v)
  symm : ∀ (n : ℕ) (g : AuxStruct22 n → ℂ) (y u v : AuxStruct22 n), ContDiffAt ℝ 2 g y →
    aux_sym_1609 (fun z => aux_sym_1609 g z u) y v = aux_sym_1609 (fun z => aux_sym_1609 g z v) y u
  parts : ∀ (n : ℕ) (O : Set (AuxStruct22 n)) (g θ : AuxStruct22 n → ℂ) (v : AuxStruct22 n), IsOpen O → ContDiffOn ℝ ∞ g O → auxDef_8083 O θ →
    auxDef_8083 O (fun z => g z * θ z) ∧ auxDef_8083 O (fun z => conj (θ z)) ∧ auxDef_8083 O (fun z => aux_sym_310 θ z v) ∧
    auxDef_8083 O (fun z => aux_sym_1609 θ z v) ∧ ∫ y in O, g y * aux_sym_310 θ y v = -∫ y in O, aux_sym_310 g y v * θ y ∧
    ∫ y in O, g y * aux_sym_1609 θ y v = -∫ y in O, aux_sym_1609 g y v * θ y
  aux_sym_8525 : ∀ (n k : ℕ) (t : Fin k → AuxStruct22 n → ℝ) (φ : AuxStruct22 n → ℝ) (y a : AuxStruct22 n) (b : ℂ),
    (∀ i, ContDiffAt ℝ 2 (t i) y) → aux_sym_3781 (∑ i, t i) φ y a b = ∑ i, aux_sym_3781 (t i) φ y a b
  complex_fld_4 : ∀ (n : ℕ) (τ τ' φ φ' : AuxStruct22 n → ℝ) (y a : AuxStruct22 n) (b : ℂ),
    (τ =ᶠ[𝓝 y] τ' → φ =ᶠ[𝓝 y] φ' → aux_sym_3781 τ φ y a b = aux_sym_3781 τ' φ' y a b) ∧ (y ∉ tsupport τ → aux_sym_3781 τ φ y a b = 0)

def integrableIntegralComplexDef_3 : Prop := ∀ (n : ℕ) (φ τ : AuxStruct22 n → ℝ) (α : AuxStruct22 n → AuxStruct22 n) (b : AuxStruct22 n → ℂ)
  (γ : Fin n → Fin n → AuxStruct22 n → ℂ) (R : ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ τ → (∀ y, 0 ≤ τ y) → MemLp α 2 → MemLp b 2 →
  (∀ j k, MemLp (γ j k) 2) → (∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0 ∧ ∀ j k, γ j k y = 0) →
  (∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0) → integralComplexDef_12 univ α γ → integralComplexSumDef univ (fun y => Real.exp (-φ y) • α y) b →
    Integrable (fun y => aux_sym_3781 τ φ y (α y) (b y)) ∧ ∫ y, aux_sym_3781 τ φ y (α y) (b y) ≤ 0

def measureIntegrableIntegralDef : Prop := ∀ (n : ℕ) (O : Set (AuxStruct22 n)) (φ τ : AuxStruct22 n → ℝ) (α : AuxStruct22 n → AuxStruct22 n) (b : AuxStruct22 n → ℂ),
  IsOpen O → ContDiffOn ℝ ∞ φ O → auxDef_9720 O τ → MemLp α 2 (volume.restrict O) → MemLp b 2 (volume.restrict O) →
  integralComplexDef_12 O α 0 → integralComplexSumDef O (fun y => Real.exp (-φ y) • α y) b →
    IntegrableOn (fun y => aux_sym_3781 τ φ y (α y) (b y)) O ∧ ∫ y in O, aux_sym_3781 τ φ y (α y) (b y) ≤ 0

def sumDef_8 : Prop := ∀ (n : ℕ) (B : Set (AuxStruct22 n)) (τ : AuxStruct22 n → ℝ), IsOpen B → auxDef_9720 B τ →
  ∃ (k : ℕ) (O : Fin k → Set (AuxStruct22 n)) (t : Fin k → AuxStruct22 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ auxDef_9720 (O i) (t i)) ∧ τ = ∑ i, t i

def AuxNs4213 : Prop := ∀ (n : ℕ) (B Q : Set (AuxStruct22 n)), compactDef_5 B → IsCompact Q → Q ⊆ B →
  ∃ (G : Set (AuxStruct22 n)) (κ : AuxStruct22 n → ℝ), IsOpen G ∧ Q ⊆ G ∧ IsCompact (closure G) ∧ closure G ⊆ B ∧
    ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ aux_sym_3547 κ y v) ∧
    ∀ y ∈ B \ G, 1 ≤ κ y ∧ ∀ v, aux_sym_1914 v ≤ aux_sym_3547 κ y v

def compactExpDef : Prop := ∀ (n : ℕ) (B Q : Set (AuxStruct22 n)) (τ : AuxStruct22 n → ℝ), compactDef_5 B → IsCompact Q → Q ⊆ B →
  ContDiffOn ℝ ∞ τ B → (∀ y ∈ B, 0 < τ y) → ∃ (G W : Set (AuxStruct22 n)) (τ' : AuxStruct22 n → ℝ), IsOpen G ∧ IsOpen W ∧ Q ⊆ G ∧
    G ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ B ∧ auxDef_9720 W τ' ∧ EqOn τ' τ G ∧ ∀ ε > (0 : ℝ), ∃ κ : AuxStruct22 n → ℝ,
      ContDiffOn ℝ ∞ κ B ∧ (∀ y ∈ Q, κ y = 0) ∧ (∀ y ∈ B, 0 ≤ κ y ∧ ∀ v, 0 ≤ aux_sym_3547 κ y v) ∧
      ∀ y ∈ W \ G, Real.exp (-κ y) ≤ ε ∧ ∀ v, aux_sym_3547 τ' y v ≤ τ' y * aux_sym_3547 κ y v + ε * aux_sym_1914 v

def AuxNs5542 : Prop := ∀ (n : ℕ) (s : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) (L : ℝ), ContDiffAt ℝ 2 s y → s y ≤ 0 →
  Real.exp (s y) * (3 - s y - Real.exp (s y) + 4 * Real.exp (-s y)) ≤ 8 ∧ (0 ≤ L → 0 ≤ L + aux_sym_3547 s y v →
    L + aux_sym_3547 s y v ≤ (3 - s y - Real.exp (s y)) * L - aux_sym_3547 (fun z => 3 - s z - Real.exp (s z)) y v -
      ‖complexDef_197 (fun z => 3 - s z - Real.exp (s z)) y v‖ ^ 2 / (4 * Real.exp (-s y)))

def complexAnalyticDerivDef_10 : Prop := ∀ (n : ℕ) (y : AuxStruct22 n) (δ : ℝ), 0 < δ →
  (∀ (ι : Type) [Fintype ι] (G : AuxStruct22 n → ι → ℂ), (∀ i, AnalyticAt ℂ (fun z => G z i) y) →
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + aux_sym_1914 (G z))) y ∧ ∀ v, 0 ≤ aux_sym_3547 (fun z => Real.log (δ + aux_sym_1914 (G z))) y v) ∧
  ∀ l : AuxStruct22 n → ℂ, AnalyticAt ℂ l y → ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
    aux_sym_3547 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v = δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2

def AuxNs200 : Prop := ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧
  ∀ z, ‖1 + z * h z‖ ≤ 1 ∧ ‖aux_sym_1609 h z 1‖ ≤ c / ε ^ 2 ∧ (ε / 2 ≤ ‖z‖ → 1 + z * h z = 0)

def mvpolyComplexCompactDef : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ B : ℕ → Set (AuxStruct22 n), Monotone B ∧
  ⋃ k, B k = {ξ | MvPolynomial.eval ξ Δ ≠ 0} ∧
  ∀ k, compactDef_5 (B k) ∧ IsCompact (closure (B k)) ∧ closure (B k) ⊆ {ξ | MvPolynomial.eval ξ Δ ≠ 0}

def nnrealDef_178 : Prop := ∀ (n : ℕ) (a : AuxStruct22 (n + 1)),
  (∀ z, AnalyticAt ℂ (aux_sym_3447 a) z ∧ ‖aux_sym_3447 a z‖ ^ 2 ≤ (1 + aux_sym_1914 a) * (1 + aux_sym_1914 z) ∧ (aux_sym_3447 a z = 0 ↔ aux_sym_240 a (Fin.tail z) = z) ∧
    aux_sym_1914 z = ‖z 0‖ ^ 2 + aux_sym_1914 (Fin.tail z : AuxStruct22 n)) ∧ Differentiable ℂ (aux_sym_240 a) ∧
  ∀ (G : AuxStruct22 n → ℝ≥0∞) (ε : ℝ),
    ∫⁻ z in {z | ‖aux_sym_3447 a z‖ < ε}, G (Fin.tail z) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η

def complexNormExpDef : Prop := ∀ (w : ℂ) (q c t : ℝ) (m : ℕ), 0 ≤ q → 0 ≤ c → 0 < t →
  ⨆ k : ℕ, ENNReal.ofReal (‖w‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + q) + m * Real.log t))) =
    ‖w‖ₑ ^ 2 * (ENNReal.ofReal q ^ (-c) * ENNReal.ofReal (t ^ m)⁻¹)

def AuxNs4457 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (ψ : Y → ℝ) (c : ℝ)
  (T : Set (Y → AuxStruct22 n)) (a : Y → AuxStruct22 n), AEStronglyMeasurable ψ μ → (∀ᵐ x ∂μ, |ψ x| ≤ c) → (∀ t ∈ T, MemLp t 2 μ) →
  MemLp a 2 μ → ∃ α : Y → AuxStruct22 n, MemLp α 2 μ ∧ (∀ t ∈ T, ∫ x, aux_sym_352 (α x) (t x) ∂μ = 0) ∧
    ∫ x, aux_sym_1914 (α x) * Real.exp (-ψ x) ∂μ ≤ ∫ x, aux_sym_1914 (a x) * Real.exp (ψ x) ∂μ ∧
    ∀ v : Y → AuxStruct22 n, MemLp v 2 μ → (∀ t ∈ T, ∫ x, aux_sym_352 (v x) (t x) ∂μ = 0) →
      ∫ x, aux_sym_352 (v x) (a x) ∂μ = ∫ x, aux_sym_352 (v x) (Real.exp (-ψ x) • α x) ∂μ

def auxDef_14225 : Prop := ∀ (Y V : Type) [MeasurableSpace Y] [AddCommGroup V] [Module ℂ V] (μ : Measure Y)
  (D : V → Y → ℂ) (Λ : V →ₗ[ℂ] ℂ) (M : ℝ), 0 ≤ M → (∀ a, MemLp (D a) 2 μ) → (∀ a a', D (a + a') =ᵐ[μ] D a + D a') →
  (∀ (c : ℂ) (a : V), D (c • a) =ᵐ[μ] c • D a) → (∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂μ) →
    ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ x, ‖h x‖ ^ 2 ∂μ ≤ M ∧ ∀ a, Λ a = ∫ x, h x * D a x ∂μ

def AuxNs385 : Prop := ∀ P : ℕ → (ℕ → ℕ) → Prop,
  (∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ)) →
  (∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ → P i ν') → ∃ ν, StrictMono ν ∧ ∀ i, P i ν

end aux_sym_5167.aux_sym_7962.AuxNs289
