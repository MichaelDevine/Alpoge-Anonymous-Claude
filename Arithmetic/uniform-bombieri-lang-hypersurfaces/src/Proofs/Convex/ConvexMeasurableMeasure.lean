import Proofs.Measure.MeasureIntegralMvpolyDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def mvpolyComplexDerivDef_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.aux_sym_124 ξ).ncard = U.aux_sym_377) ∧
  (∀ O : Set (AuxStruct22 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.aux_sym_377 → AuxStruct22 n → X, (∀ i, U.auxDef_2664 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.aux_sym_124 ξ)) ∧
  (∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.aux_sym_8435 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.auxDef_2664 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.aux_sym_8435 f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.aux_sym_8435 f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, aux_sym_2191.auxDef_10289 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def AuxNs1467 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, g x) ∧ U.aux_sym_127 g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.aux_decl_58 w) : Set (X → ℂ)) = U.aux_decl_58 w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.aux_decl_379 φ) : Set (X → ℂ)) = U.aux_decl_379 φ) ∧
  U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def AuxNs6112 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : aux_sym_2191 X n)
  (π : X' → X) (d : ℕ), U.mvpolyEvalDef_9 → U.AuxNs151 π d → (U.pull π).mvpolyEvalDef_9 ∧ (U.pull π).aux_sym_377 = d * U.aux_sym_377 ∧
  (∀ f, U.aux_sym_8435 f → (U.pull π).aux_sym_8435 (f ∘ π)) ∧ (∀ f, U.AuxNs3221 f → (U.pull π).AuxNs3221 (f ∘ π)) ∧
  (∀ B, U.AuxNs670 B → (U.pull π).AuxNs670 (B ∘ π)) ∧ (∀ φ, U.AuxNs627 φ → (U.pull π).AuxNs627 (φ ∘ π)) ∧
  (∀ f, (U.pull π).aux_sym_8435 f → U.aux_sym_8435 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).aux_sym_127 g = U.aux_sym_127 fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.auxDef_8378 V J → (∀ f, (U.pull π).AuxNs3221 f → (V.pull π).AuxNs3221 f) →
    (U.pull π).auxDef_8378 (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).AuxNs151 ϖ e → U.AuxNs151 (π ∘ ϖ) (e * d)

def auxDef_13762 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)), U.mvpolyEvalDef_9 →
  (∀ᵐ a : AuxStruct22 (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).mvpolyEvalDef_9 ∧ (U.slice a).aux_sym_377 = U.aux_sym_377 ∧
    (∀ f, U.aux_sym_8435 f → (U.slice a).aux_sym_8435 f) ∧ (∀ f, U.AuxNs3221 f → (U.slice a).AuxNs3221 f) ∧
    (∀ B, U.AuxNs670 B → (U.slice a).AuxNs670 B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def auxDef_10499 : Prop := ∀ n : ℕ, (aux_sym_51 n).NeBot ∧ (∀ᶠ L in aux_sym_51 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (AuxStruct22 (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in aux_sym_51 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : aux_sym_2191 X 1), C.aux_sym_215 (0, 1) = C) ∧
  (∀ (X : Type) (U : aux_sym_2191 X (n + 2)) (a : AuxStruct22 (n + 2)) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1)), (U.slice a).aux_sym_215 L =
    U.aux_sym_215 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)), U.mvpolyEvalDef_9 → ∀ᶠ L in aux_sym_51 n,
    (U.aux_sym_215 L).mvpolyEvalDef_9 ∧ (U.aux_sym_215 L).aux_sym_377 = U.aux_sym_377 ∧ (∀ f, U.aux_sym_8435 f → (U.aux_sym_215 L).aux_sym_8435 f) ∧
    (∀ f, U.AuxNs3221 f → (U.aux_sym_215 L).AuxNs3221 f) ∧ (∀ B, U.AuxNs670 B → (U.aux_sym_215 L).AuxNs670 B) ∧
    (∀ φ, U.AuxNs627 φ → (U.aux_sym_215 L).AuxNs627 φ) ∧ (U.aux_sym_215 L).Le U.α (U.aux_sym_215 L).α ∧ (U.aux_sym_215 L).Le (U.aux_sym_215 L).α U.α

def integralComplexDerivDef_13 : Prop := ∀ (n : ℕ) (O : Set (AuxStruct22 n)) (h f : AuxStruct22 n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def mvpolyPolyComplexDef_9 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.AuxNs3221 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.AuxNs3221 f → U.AuxNs3221 g → U.AuxNs3221 (f + g) ∧ U.AuxNs3221 (f * g)) ∧
  (∀ f g, U.AuxNs3221 f → EqOn f g U.Ω → U.AuxNs3221 g) ∧
  (∀ f, U.AuxNs3221 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.aux_sym_124 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.AuxNs3221 f → (∀ x ∈ U.Ω, f x ≠ 0) → U.AuxNs3221 f⁻¹) ∧
  U.AuxNs670 0 ∧ U.AuxNs670 U.α ∧ (∀ B B', U.AuxNs670 B → U.AuxNs670 B' → U.AuxNs670 (B + B')) ∧
  ∀ φ, U.AuxNs627 φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def mvpolyComplexDistDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (h_step_30717 : AuxStruct22 n) (r b : ℝ), U.mvpolyEvalDef_9 → (∀ i, f i ∈ U.aux_decl_379 ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall h_step_30717 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.aux_sym_124 ξ, aux_sym_273 f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.aux_sym_124 ξ, aux_sym_273 f x ≤ b * max 1 (‖ξ - h_step_30717‖ / r) ^ (2 * m)

def mvpolyEvalDef_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.mvpolyEvalDef_9 → (∀ i, U.AuxNs627 (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.aux_decl_76 φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.aux_decl_379 (φ + (c : ℝ) • U.α)

def submoduleComplexDef_8 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : Submodule ℂ (X → ℂ))
  (ξ : AuxStruct22 n), U.mvpolyEvalDef_9 → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.aux_sym_8435 f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.aux_sym_377 * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.aux_sym_124 ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def submoduleComplexDef_27 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  (∀ m : ℕ, dim (U.aux_decl_379 ((m : ℝ) • U.α)) ≤ U.aux_sym_377 * (m + n).choose n) ∧ ∀ φ, U.AuxNs627 φ →
    Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_76 φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 φ)) ∧
    (∀ f ∈ U.aux_decl_76 φ ∪ U.aux_decl_379 φ, U.AuxNs3221 f) ∧ U.aux_decl_379 φ ⊆ U.aux_decl_76 (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.aux_decl_76 (s • φ)) : ℝ) ≤ C * s ^ n

def auxDef_12298 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X n) (J : X → ℂ), U.auxDef_10289 →
  U.auxDef_8378 V J → V.auxDef_10289 ∧ (∀ B, U.AuxNs670 B → V.AuxNs670 B) ∧ (∀ φ, U.AuxNs627 φ → V.AuxNs627 φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.AuxNs151 π d → V.AuxNs151 π d ∧
    (∀ f, (U.pull π).aux_sym_8435 f → (V.pull π).aux_sym_8435 f) ∧ (∀ f, (U.pull π).AuxNs3221 f → (V.pull π).AuxNs3221 f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).aux_sym_127 g = (U.pull π).aux_sym_127 fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).aux_decl_76 φ, ∃ g ∈ (U.pull π).aux_decl_76 φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).aux_decl_379 φ, ∃ g ∈ (U.pull π).aux_decl_379 φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).aux_decl_76 φ) = dim ((U.pull π).aux_decl_76 φ) ∧ dim ((V.pull π).aux_decl_379 φ) = dim ((U.pull π).aux_decl_379 φ)

def aux_sym_2191.Indep {X ι : Type} {n : ℕ} (U : aux_sym_2191 X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def complexDef_607 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (g : X → ℂ), U.auxDef_10289 →
  U.AuxNs3221 g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.auxDef_8378 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.AuxNs3221 (f i)) → U.AuxNs3221 h → U.Indep f h →
    ∃ V J, U.auxDef_8378 V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def auxDef_12150 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.auxDef_10289 → (∀ i, U.AuxNs3221 (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : aux_sym_2191 X n) (J h : X → ℂ) (C : ℝ), U.auxDef_8378 V J ∧ U.AuxNs3221 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      aux_sym_273 W x ≤ C * (‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) ≤ C * aux_sym_273 W x

def complexOptionDef_17 (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def complexNormDef_42 (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def aux_sym_2191.mvpolyComplexContinuousDef {X ι : Type} [TopologicalSpace X] (C : aux_sym_2191 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (complexNormDef_42 (e i) r) ∧
    ∀ s ∈ complexNormDef_42 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = complexOptionDef_17 (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ complexNormDef_42 (e z.1) r ∧ σ z.1 z.2 = x

def complexEventuallyNhdsDef_13 {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def complexOptionDef_16 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1), C.mvpolyEvalDef_9 →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.mvpolyComplexContinuousDef β e σ r

def integralMvpolyComplexDef : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  (∀ f i, C.aux_sym_8435 f → DifferentiableOn ℂ (f ∘ σ i) (complexNormDef_42 (e i) r)) ∧
  (∀ f, C.aux_sym_8435 f → (C.AuxNs3221 f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.AuxNs179 φ → ∃ a : ℤ, complexEventuallyNhdsDef_13 (σ i) φ a) ∧ (∀ φ i, C.AuxNs627 φ → ∃ a, complexEventuallyNhdsDef_13 (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, complexEventuallyNhdsDef_13 (σ i) φ (a i)) → C.auxDef_8461 φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.aux_sym_377) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.aux_sym_127 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in complexNormDef_42 (e i) (r / 2), g (σ i s) * ‖deriv (complexOptionDef_17 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def aux_decl_653 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1), C.mvpolyEvalDef_9 →
  (∀ φ δ, C.auxDef_8461 φ δ → C.aux_sym_327 φ = δ) ∧ C.aux_sym_327 C.α = C.aux_sym_377 ∧
  (∀ f, C.AuxNs3221 f → (∀ x ∈ C.Ω, f x ≠ 0) → C.aux_sym_327 (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.AuxNs670 B → 0 ≤ C.aux_sym_327 B) ∧ ∀ φ, C.AuxNs627 φ → C.auxDef_8461 φ (C.aux_sym_327 φ) ∧
    (∀ c : ℝ, C.aux_sym_327 (c • φ) = c * C.aux_sym_327 φ) ∧
    (∀ ψ, C.AuxNs627 ψ → C.aux_sym_327 (φ + ψ) = C.aux_sym_327 φ + C.aux_sym_327 ψ ∧ (C.Le φ ψ → C.aux_sym_327 φ ≤ C.aux_sym_327 ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.AuxNs151 π d →
      (C.pull π).aux_sym_327 (φ ∘ π) = d * C.aux_sym_327 φ

end aux_sym_5167.aux_sym_7962
