import Proofs.Convex.ConvexMeasurableMeasureDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace aux_sym_5167.aux_sym_7962.AuxNs289
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083 compactDef_5)

def measurableIntegrableIntegralDef_2 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (φ : Y → ℝ)
  (τ : AuxStruct22 n → ℝ) (α : Y → AuxStruct22 n) (b : Y → ℂ), C.aux_sym_8606 → C.auxDef_101 φ → auxDef_9720 C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.aux_sym_223 α → C.complexDef_408 (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => aux_sym_3781 τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, aux_sym_3781 τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def auxDef_8624 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → AuxStruct22 n) (b : Y → ℂ), C.aux_sym_8606 → ContinuousOn ψ C.aux_sym_94 → (∀ x ∈ C.aux_sym_94, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.complexDef_408 a b → MemLp v 2 C.μ → C.aux_sym_223 v → ∃ α : Y → AuxStruct22 n, MemLp α 2 C.μ ∧ C.aux_sym_223 α ∧
    C.complexDef_408 (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, aux_sym_1914 (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, aux_sym_1914 (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, aux_sym_352 (v x) (a x) ∂C.μ = ∫ x, aux_sym_352 (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def auxDef_7521 : Prop := ∀ (n : ℕ) (τ ψ : AuxStruct22 n → ℝ) (y v a : AuxStruct22 n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ aux_sym_3547 ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - aux_sym_3547 τ y a - ‖complexDef_197 τ y a‖ ^ 2 / A →
    ‖aux_sym_352 v a‖ ^ 2 ≤ F * (τ y * L - aux_sym_3547 τ y a - ‖complexDef_197 τ y a‖ ^ 2 / A) →
      2 * ‖aux_sym_352 v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (aux_sym_3781 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (aux_sym_3547 τ y a ≤ τ y * L + ε ^ 2 * aux_sym_1914 a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖aux_sym_352 v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * aux_sym_3781 τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (aux_sym_1914 a * Real.exp (-ψ y)) +
      ε * (aux_sym_1914 v * Real.exp (-f)))

def measurableIntegrableIntegralDef : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (φ F : Y → ℝ)
  (τ A : AuxStruct22 n → ℝ) (v : Y → AuxStruct22 n), C.aux_sym_8606 → compactDef_5 C.base → C.aux_decl_1008 φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.AuxNs124 v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.aux_sym_94, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.aux_sym_5807 φ x a - aux_sym_3547 τ (C.p x) a - ‖complexDef_197 τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖aux_sym_352 (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.aux_sym_5807 φ x a - aux_sym_3547 τ (C.p x) a - ‖complexDef_197 τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.auxDef_101 a → C.compactDef K a → ‖∫ x, aux_sym_352 (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.aux_sym_3308 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def measurableIntegralComplexDef : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (w : Y → ℝ)
  (v : Y → AuxStruct22 n) (M : ℝ), C.aux_sym_8606 → ContinuousOn w C.aux_sym_94 → (∀ x ∈ C.aux_sym_94, 0 < w x) → C.auxDef_101 v → 0 ≤ M →
  (∀ a K, C.auxDef_101 a → C.compactDef K a → ‖∫ x, aux_sym_352 (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.aux_sym_3308 a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.auxDef_2664 O σ → integralComplexDef_6 O (u ∘ σ) (v ∘ σ)

def AuxNs315 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (u : Y → ℂ)
  (v : Y → AuxStruct22 n), C.aux_sym_8606 → C.AuxNs124 v → (∀ O σ, C.auxDef_2664 O σ → integralComplexDef_6 O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.AuxNs6072 u' v ∧ u' =ᵐ[C.μ] u

def auxDef_803 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (φ F : Y → ℝ)
  (s : AuxStruct22 n → ℝ) (v : Y → AuxStruct22 n), C.aux_sym_8606 → compactDef_5 C.base → C.aux_decl_1008 φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.AuxNs124 v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.aux_sym_94, 0 ≤ F x ∧ ∀ a, 0 ≤ C.aux_sym_5807 φ x a + aux_sym_3547 s (C.p x) a ∧
    ‖aux_sym_352 (v x) a‖ ^ 2 ≤ F x * (C.aux_sym_5807 φ x a + aux_sym_3547 s (C.p x) a)) → ∃ u, C.AuxNs6072 u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def complexDef_281 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y (n + 1))
  (a : AuxStruct22 (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.aux_sym_8606 → ContinuousOn φ C.aux_sym_94 → C.complexDerivDef_27 a f →
  ∃ (N : Set (AuxStruct22 (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, aux_sym_3447 a z = 0 → z ∈ N) ∧
    (C.aux_decl_105 N).aux_sym_8435 g ∧ (∀ x ∈ C.aux_sym_94, aux_sym_3447 a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {aux_sym_240 a (Fin.tail z)}, wt f φ x

def AuxNs10 : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y (n + 1))
  (a : AuxStruct22 (n + 1)) (g : Y → ℂ) (ε : ℝ), C.aux_sym_8606 → 0 < ε → (C.aux_decl_105 (C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε})).aux_sym_8435 g →
  ∃ (G : Y → ℂ) (v : Y → AuxStruct22 (n + 1)), C.AuxNs124 v ∧ (∀ u, C.AuxNs6072 u v → C.aux_sym_8435 fun x => G x - aux_sym_3447 a (C.p x) * u x) ∧
    ∀ x ∈ C.aux_sym_94, ‖G x‖ ≤ ‖g x‖ ∧ (aux_sym_3447 a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖aux_sym_3447 a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖aux_sym_352 (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * aux_sym_3547 (fun z => Real.log (ε ^ 2 + ‖aux_sym_3447 a z‖ ^ 2)) (C.p x) w

def measurableIntegralComplexDef_6 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.aux_sym_8606 → compactDef_5 C.base →
  C.aux_decl_1008 φ → 0 < ε → ε ≤ 1 → (C.aux_decl_105 (C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε})).aux_sym_8435 g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.aux_sym_8435 F ∧ (∀ x ∈ C.aux_sym_94, aux_sym_3447 a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + aux_sym_1914 a) * M

def measurableIntegralComplexDef_7 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (B : Set (AuxStruct22 (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.aux_sym_8606 →
  compactDef_5 B → IsCompact (closure B) → closure B ⊆ C.base → C.aux_decl_1008 φ → C.complexDerivDef_27 a f →
  C.aux_sym_7183 a (wt f (φ + C.α)) ≤ M → ∃ F, (C.aux_decl_105 B).aux_sym_8435 F ∧ (∀ x, C.p x ∈ B → aux_sym_3447 a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + aux_sym_1914 a) * M

def AuxNs443 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n) (F : ℕ → Y → ℂ),
  C.aux_sym_8606 → (∀ x ∈ C.aux_sym_94, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.aux_sym_8435 G ∧ ∀ x ∈ C.aux_sym_94, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def AuxNs370 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n)
  (B : ℕ → Set (AuxStruct22 n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.aux_sym_8606 → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.aux_sym_94) → Antitone φ → M < ⊤ →
  (∀ k, (C.aux_decl_105 (B k)).aux_sym_8435 (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.aux_sym_8435 G ∧ (∀ x ∈ C.aux_sym_94, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def measurableIntegralMvpolyDef : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.aux_sym_8606 → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.aux_decl_1008 (φ k)) → Antitone φ → C.complexDerivDef_27 a f →
  (∀ k, C.aux_sym_7183 a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.aux_sym_8435 F ∧ (∀ x ∈ C.aux_sym_94, aux_sym_3447 a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + aux_sym_1914 a) * M

def aux_sym_956 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.mvpolyEvalDef_9 → ∃ C : AuxNs2555 U.Ω n, C.aux_sym_8606 ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.aux_sym_8435 f ↔ C.aux_sym_8435 fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.aux_sym_127 g = ∫⁻ x, g x ∂C.μ

def measurableComplexEnnrealDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) [MeasurableSpace U.Ω]
  (C : AuxNs2555 U.Ω (n + 1)) (a : AuxStruct22 (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).aux_sym_8435 f → C.complexDerivDef_27 a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.aux_sym_7183 a g ≤ (U.slice a).aux_sym_127 g'

end aux_sym_5167.aux_sym_7962.AuxNs289
