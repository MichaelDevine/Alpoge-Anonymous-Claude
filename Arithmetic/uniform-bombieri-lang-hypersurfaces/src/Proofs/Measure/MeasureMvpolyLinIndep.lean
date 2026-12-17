import Proofs.Measure.MeasureComplexEventually2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def aux_sym_2191.aux_sym_8850 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = b}

def aux_sym_2191.auxDef_2247 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (f : X → ℂ) (ξ : AuxStruct22 n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.aux_sym_124 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def aux_sym_2191.AuxNs1162 {X : Type} [TopologicalSpace X] {n : ℕ} (U V : aux_sym_2191 X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.auxDef_8378 V J) ∧ ∃ h ∈ V.aux_decl_379 (φ - V.α), h ≠ 0

namespace aux_sym_116

def auxDef_10178 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (χ : X → ℝ), U.mvpolyEvalDef_9 → U.AuxNs627 χ →
  ∃ c : ℕ, ∀ φ, U.AuxNs627 φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.aux_decl_76 (φ + t • χ)) ≤ dim (U.aux_decl_76 (φ + (c : ℝ) • U.α)) ∧
    dim (U.aux_decl_379 (φ + t • χ)) ≤ dim (U.aux_decl_379 (φ + (c : ℝ) • U.α))

def complexDef_50 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : aux_sym_2191 X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.auxDef_10289 → U.AuxNs151 π d → U.AuxNs627 φ → U.AuxNs627 β →
  h ∈ U.aux_decl_379 β → h ≠ 0 → dim (U.aux_decl_76 φ) ≤ dim (U.aux_decl_76 (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).aux_decl_76 (φ ∘ π)) ≤ dim ((U.pull π).aux_decl_76 ((φ + (k : ℝ) • β) ∘ π))

def frequentlyFilterDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) (c : ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs627 φ → (∀ χ, U.AuxNs627 χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_76 (s • φ + χ))) →
    c ≤ U.aux_sym_10069 φ) ∧
  (c < U.aux_sym_10069 φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_379 ((k : ℝ) • (φ + ε • U.α))))

def tendstoNhdsDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 φ → 0 ≤ U.aux_sym_10069 φ ∧ (∀ c > (0 : ℝ), U.aux_sym_10069 (c • φ) = c ^ (n + 1) * U.aux_sym_10069 φ) ∧
  Tendsto (fun ε : ℝ => U.aux_sym_10069 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.aux_sym_10069 φ)) ∧
  (∀ β, U.AuxNs627 β → U.aux_sym_7037 β → ∀ t ≥ (0 : ℝ), U.aux_sym_10069 φ ≤ U.aux_sym_10069 (φ + t • β)) ∧ (∀ B, U.AuxNs670 B → U.aux_sym_7037 B) ∧
  (U.Le 0 φ → U.aux_sym_7037 φ) ∧ (0 < U.aux_sym_10069 φ → ∀ ε > (0 : ℝ), U.aux_sym_7037 (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.aux_sym_7037 φ → ∀ ε > (0 : ℝ), U.aux_sym_7037 (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.aux_sym_7037 ((c : ℝ) • U.α - φ)

def complexDef_532 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.auxDef_10289 → U.auxDef_8378 V J → U.AuxNs627 φ → V.aux_sym_10069 φ = U.aux_sym_10069 φ ∧ (V.aux_sym_7037 φ ↔ U.aux_sym_7037 φ)

def AuxNs95 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : aux_sym_2191 X n) (J J' : X → ℂ), U.auxDef_10289 →
  U.auxDef_8378 V J → U.auxDef_8378 V' J' → ∃ (T : aux_sym_2191 X n) (I I' : X → ℂ), T.p = U.p ∧ V.auxDef_8378 T I ∧ V'.auxDef_8378 T I'

def auxDef_8902 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : aux_sym_2191 X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.auxDef_10289 → U.AuxNs151 π e → U.AuxNs627 φ → (U.pull π).aux_sym_10069 (φ ∘ π) ≤ e * U.aux_sym_10069 φ

def tendstoNhdsFilterDef_7 : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def auxDef_10079 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)), U.mvpolyEvalDef_9 →
  (∀ φ, U.AuxNs627 φ → (∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = U.aux_sym_8850 φ) ∧ (∀ c : ℝ, U.aux_sym_8850 (c • φ) = c * U.aux_sym_8850 φ) ∧
    ∀ ψ, U.AuxNs627 ψ → U.aux_sym_8850 (φ + ψ) = U.aux_sym_8850 φ + U.aux_sym_8850 ψ) ∧ ∀ B, U.AuxNs670 B → 0 ≤ U.aux_sym_8850 B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.aux_decl_76 (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.aux_sym_377) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.aux_decl_76 (B + (m : ℝ) • U.α)) - dim (U.aux_decl_76 ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.aux_sym_8850 B))

def auxDef_1822 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)), U.auxDef_10289 →
  0 < U.aux_sym_377 ∧ U.aux_sym_10069 U.α = U.aux_sym_377 ∧ ∀ B, U.AuxNs670 B → ∀ t : ℝ, U.aux_sym_377 + t * ((n + 1) * U.aux_sym_8850 B) ≤ U.aux_sym_10069 (U.α + t • B)

def auxDef_4676 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.auxDef_10289 → U.AuxNs627 φ → U.AuxNs670 B → 0 < s → U.AuxNs1162 V (s • φ) →
    V.aux_sym_377 / s ^ (n + 1) + t * ((n + 1) * V.aux_sym_8850 B / s ^ n) ≤ U.aux_sym_10069 (φ + t • B)

def auxDef_196 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ : X → ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs627 φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.aux_decl_76 φ) ∧ ∀ f ∈ U.aux_decl_76 φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * aux_sym_273 W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.aux_decl_379 φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.aux_sym_8435 f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * aux_sym_273 W x

def AuxNs2755 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.auxDef_10289 → U.AuxNs627 φ → (∀ i, W i ∈ U.aux_decl_379 φ) → W ≠ 0 → ∃ (V : aux_sym_2191 X n) (h : X → ℂ) (C : ℝ),
    U.AuxNs1162 V (φ + U.α) ∧ U.AuxNs3221 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      aux_sym_273 W x * (1 + aux_sym_1914 (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)))

def auxDef_248 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ : X → ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs627 φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.aux_decl_379 (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.aux_decl_379 (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * aux_sym_273 W x

def auxDef_5919 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 φ → 0 < U.aux_sym_10069 φ → ∀ ε > (0 : ℝ), ∃ (V : aux_sym_2191 X (n + 1)) (l : ℕ), 0 < l ∧
    U.AuxNs1162 V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.aux_sym_10069 φ ≤ V.aux_sym_377

def AuxNs3913 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def derivDef_3 : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def sumDef_152 : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : aux_sym_2191 X (n + 1))
  (B : ι → X → ℝ), U.auxDef_10289 → (∀ i, U.AuxNs627 (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.aux_sym_10069 (∑ i, x i • B i)) ∧
    ∀ φ β, U.AuxNs627 φ → U.AuxNs627 β → (∀ V J, U.auxDef_8378 V J → 0 ≤ V.aux_sym_8850 β) → U.aux_sym_10069 φ ≤ U.aux_sym_10069 (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (β : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 β → ((∀ t > (0 : ℝ), 0 < U.aux_sym_10069 (U.α + t • β)) ∨ ∀ V J, U.auxDef_8378 V J → 0 ≤ V.aux_sym_8850 β) →
    ∀ ε > (0 : ℝ), U.aux_sym_7037 (β + ε • U.α)

def AuxNs4099 : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : aux_sym_2191 X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.mvpolyEvalDef_9 → U.AuxNs151 π d → 0 < k → (∀ i, U.aux_sym_8435 (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).aux_decl_58 ((U.pull π).aux_decl_192 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def AuxNs337 : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : aux_sym_2191 X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.mvpolyEvalDef_9 → U.AuxNs151 π d → U.AuxNs627 φ →
    d * U.aux_sym_10069 (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).aux_decl_76 (φ ∘ π))

def auxDef_12178 : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → AuxStruct22 (n + 1)), U.auxDef_10289 → U.AuxNs627 Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ), (∀ x ∈ U.aux_sym_124 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.auxDef_2247 σ (ξ j) (k * μ)) →
    r * U.aux_sym_377 * μ ^ (n + 1) ≤ U.aux_sym_10069 (Λ + (μ : ℝ) • U.α)

def auxDef_10182 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (Λ : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → AuxStruct22 (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.aux_sym_377 * μ ^ (n + 1) ≤ U.aux_sym_10069 (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ), (∀ i, U.auxDef_2247 σ (ξ i) (k * μ)) → σ = 0

def auxDef_6385 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (ξ : Fin r → AuxStruct22 (n + 1)),
  U.auxDef_10289 → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : aux_sym_2191 X (n + 1)) (χ : X → ℝ),
    U.auxDef_8378 V 1 ∧ V.p = U.p ∧ V.AuxNs179 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.AuxNs627 Λ → ∀ f ∈ V.aux_decl_379 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.aux_decl_379 Λ, EqOn g f V.Ω ∧ ∀ i, U.auxDef_2247 g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.AuxNs151 π d → U.AuxNs627 L →
      dim ((U.pull π).aux_decl_379 (L ∘ π)) ≤
        dim ((V.pull π).aux_decl_379 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.aux_sym_377 * (μ + n).choose (n + 1))

def continuousDef_21 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2)),
  U.mvpolyEvalDef_9 → U.continuousDef_25 y → U.AuxNs670 (aux_sym_18 y) ∧ U.AuxNs179 (aux_sym_153 y) ∧ U.Le 0 (aux_sym_153 y) ∧
  (∀ V J, U.auxDef_8378 V J → V.continuousDef_25 y) ∧
  (∀ E : AuxNs1691 (d + 2), Continuous (E.proj y) ∧ U.AuxNs151 (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AuxNs151 π e → Continuous π → (U.pull π).continuousDef_25 (y ∘ π) ∧
    ∀ E : AuxNs1691 (d + 2), continuousDef_19 y π → continuousDef_19 y (π ∘ E.proj (y ∘ π))

def aux_sym_348 : Prop := ∀ (n d μ : ℕ) (E : ℕ → AuxNs1691 (d + 2)) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1))
  (y : X → AuxStruct22 (d + 2)) (L : X → ℝ), aux_decl_562 E → U.auxDef_10289 → U.continuousDef_25 y → U.AuxNs179 L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).aux_decl_379 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • U.α) + η)

def AuxNs1525 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : aux_sym_2191 X n) (y : X → AuxStruct22 d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.AuxNs3221 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def AuxNs1215 : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2)),
  U.auxDef_10289 → IsOpen U.Ω → U.continuousDef_25 y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.AuxNs151 π e ∧ Continuous π ∧ (U.pull π).auxDef_10289 ∧ continuousDef_19 y π ∧ AuxNs1525 (U.pull π) (y ∘ π) m

def eventuallyFilterDef_4 : Prop := ∀ (n d μ m : ℕ) (E : ℕ → AuxNs1691 (d + 2)) (X : Type) [TopologicalSpace X]
  (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), aux_decl_562 E → U.auxDef_10289 →
  U.continuousDef_25 y → U.Indep (fun i x => y x (b i)) 1 → U.AuxNs179 L → 0 < μ → 0 < m → AuxNs1525 U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).aux_decl_379 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.aux_sym_10069 (L - (1 / 2 - (μ + 1) / m : ℝ) • aux_sym_18 y) + η)

def aux_decl_607 : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : aux_sym_2191 X (n + 1))
  (y : X → AuxStruct22 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.auxDef_10289 → IsOpen U.Ω → U.continuousDef_25 y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.AuxNs179 (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.AuxNs151 π e ∧ continuousDef_19 y π ∧
      AuxNs1525 (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).aux_decl_379 (L i ∘ π)) : ℝ) ≤
        e * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + η)

def AuxNs2355 : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : aux_sym_2191 X (n + 1)) (J : X → ℂ) (y : X → AuxStruct22 (d + 2)) (κ : X → ℝ) (π : X' → X), U.auxDef_10289 → U.continuousDef_25 y →
  U.AuxNs179 κ → (∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aux_sym_153 y x))) < ⊤) →
  U.auxDef_8378 V J → U.AuxNs151 π e → 0 < m → AuxNs1525 (U.pull π) (y ∘ π) m → ∀ᶠ L in aux_sym_51 n,
    e * (n * V.aux_sym_377 + (V.aux_sym_8850 κ - 2 * V.aux_sym_8850 (aux_sym_153 y) / m)) ≤ 2 * ((V.pull π).aux_sym_215 L).aux_sym_2928

def aux_decl_860 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2)) (κ : X → ℝ) : Prop :=
  U.auxDef_10289 ∧ IsOpen U.Ω ∧ U.continuousDef_25 y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.AuxNs3658 y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), aux_decl_860 U y κ → U.AuxNs1162 V (U.aux_sym_113 y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.aux_sym_377 + (n * V.aux_sym_377 + (V.aux_sym_8850 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.aux_sym_377 - (2 * n + 4) * m ^ n * ((n + 1) * V.aux_sym_8850 U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.aux_sym_10069 (κ + (m : ℝ) • U.aux_sym_113 y κ v - (1 / 2 : ℝ) • aux_sym_18 y) + η

def auxDef_2924 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2))
  (κ : X → ℝ), aux_decl_860 U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : aux_sym_2191 X (n + 1)) (l : ℕ), 0 < l →
    U.AuxNs1162 V' ((l : ℝ) • U.aux_sym_113 y κ v) → ∃ V, U.AuxNs1162 V (U.aux_sym_113 y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.aux_sym_377 / l ^ (n + 1) + c * ((n + 1) * V'.aux_sym_8850 U.α / l ^ n) ≤ V.aux_sym_377

def AuxNs370 : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def auxDef_1355 : Prop := AuxNs263 → auxDef_10178

def auxDef_13944 : Prop := AuxNs263 → complexDef_50

def auxDef_956 : Prop := AuxNs263 → auxDef_10178 → frequentlyFilterDef

def auxDef_3894 : Prop := AuxNs263 → auxDef_10178 → complexDef_50 → frequentlyFilterDef → tendstoNhdsDef

def auxDef_916 : Prop := AuxNs263 → auxDef_10178 → complexDef_50 → frequentlyFilterDef → tendstoNhdsDef → complexDef_532

def auxDef_12577 : Prop := AuxNs263 → AuxNs95

def auxDef_13282 : Prop := AuxNs263 → AuxNs4497 → frequentlyFilterDef → tendstoNhdsDef → auxDef_8902

def auxDef_2042 : Prop := AuxNs263 → AuxNs4497 → tendstoNhdsFilterDef_7 → auxDef_10079

def auxDef_7362 : Prop := AuxNs263 → AuxNs4497 → auxDef_10178 → frequentlyFilterDef → auxDef_10079 → auxDef_1822

def auxDef_2495 : Prop := AuxNs263 → tendstoNhdsDef → complexDef_532 → auxDef_1822 → auxDef_4676

def auxDef_9771 : Prop := AuxNs263 → auxDef_196

def auxDef_9261 : Prop := AuxNs263 → AuxNs2755

def auxDef_11772 : Prop := AuxNs263 → auxDef_8153 → auxDef_196 → auxDef_248

def auxDef_13796 : Prop := AuxNs263 → auxDef_10178 → frequentlyFilterDef → tendstoNhdsDef → auxDef_1822 → AuxNs2755 → auxDef_248 → auxDef_5919

def auxDef_5599 : Prop := AuxNs263 → tendstoNhdsDef → auxDef_10079 → auxDef_4676 → auxDef_5919 → AuxNs3913 → derivDef_3 → sumDef_152

def auxDef_1311 : Prop := AuxNs263 → tendstoNhdsDef → auxDef_10079 → auxDef_1822 → sumDef_152 → Dual

def auxDef_11157 : Prop := AuxNs263 → AuxNs4497 → AuxNs447 → AuxNs4099

def AuxNs3336 : Prop := AuxNs263 → frequentlyFilterDef → AuxNs4099 → AuxNs337

def auxDef_4216 : Prop := AuxNs263 → AuxNs4497 → frequentlyFilterDef → auxDef_12178

def auxDef_13388 : Prop := AuxNs263 → tendstoNhdsDef → auxDef_12178 → auxDef_10182

def auxDef_4062 : Prop := AuxNs263 → auxDef_6385

def auxDef_8506 : Prop := AuxNs263 → continuousDef_21

def auxDef_10808 : Prop := AuxNs263 → auxDef_10079 → Dual → auxDef_10182 → auxDef_6385 → continuousDef_21 → aux_sym_348

def auxDef_318 : Prop := AuxNs263 → continuousDef_21 → AuxNs1215

def auxDef_900 : Prop := AuxNs263 → tendstoNhdsDef → complexDef_532 → continuousDef_21 → aux_sym_348 → eventuallyFilterDef_4

def auxDef_12851 : Prop := AuxNs263 → AuxNs5811 → tendstoNhdsDef → auxDef_8902 → sumDef_152 → continuousDef_21 → AuxNs1215 → eventuallyFilterDef_4 → aux_decl_607

def auxDef_4772 : Prop := AuxNs263 → AuxNs4497 → auxDef_10079 → continuousDef_21 → AuxNs2355

def auxDef_3559 : Prop := AuxNs263 → AuxNs4497 → AuxNs95 → complexDef_50 → tendstoNhdsDef → complexDef_532 → auxDef_1822 → AuxNs337 → continuousDef_21
    → aux_decl_607 → AuxNs2355 → Core

def auxDef_11977 : Prop := AuxNs263 → AuxNs95 → tendstoNhdsDef → complexDef_532 → auxDef_1822 → auxDef_4676 → auxDef_196 → AuxNs2755 →
    continuousDef_21 → auxDef_2924

def auxDef_9397 : Prop := tendstoNhdsFilterDef_7 → AuxNs370

def AuxNs4169 : Prop := AuxNs263 → tendstoNhdsDef → auxDef_10079 → auxDef_1822 → auxDef_4676 → auxDef_5919 → derivDef_3 → sumDef_152 →
    Dual → continuousDef_21 → Core → auxDef_2924 → AuxNs370 → AuxNs80

structure AuxNs5867 : Prop where
  fld_1874 : tendstoNhdsFilterDef_7
  aux_sym_3118 : AuxNs3913
  aux_sym_5803 : derivDef_3
  aux_sym_2842 : auxDef_1355
  aux_sym_4992 : auxDef_13944
  aux_sym_7572 : auxDef_956
  aux_sym_1624 : auxDef_3894
  aux_sym_6452 : auxDef_916
  common : auxDef_12577
  aux_sym_9720 : auxDef_13282
  aux_sym_8654 : auxDef_2042
  aux_sym_10674 : auxDef_7362
  aux_sym_8082 : auxDef_2495
  evaluation : auxDef_9771
  aux_sym_9675 : auxDef_9261
  aux_sym_4199 : auxDef_11772
  aux_sym_9955 : auxDef_13796
  aux_sym_4093 : auxDef_5599
  dual : auxDef_1311
  diamond : auxDef_11157
  lowerBound : AuxNs3336
  aux_sym_9632 : auxDef_4216
  aux_sym_4485 : auxDef_13388
  aux_sym_1268 : auxDef_4062
  aux_sym_1577 : auxDef_8506
  star : auxDef_10808
  aux_sym_3993 : auxDef_318
  aux_sym_2378 : auxDef_900
  deep : auxDef_12851
  aux_sym_1944 : auxDef_4772
  core : auxDef_3559
  aux_sym_7847 : auxDef_11977
  limit : auxDef_9397
  positivity : AuxNs4169

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (c : AuxNs4497) (x : AuxNs447) (p : auxDef_8153) (w : AuxNs5811) :
    AuxNs80 := by
  have aux_sym_2842 := s.aux_sym_2842 l
  have aux_sym_4992 := s.aux_sym_4992 l
  have aux_sym_7572 := s.aux_sym_7572 l aux_sym_2842
  have aux_sym_1624 := s.aux_sym_1624 l aux_sym_2842 aux_sym_4992 aux_sym_7572
  have aux_sym_6452 := s.aux_sym_6452 l aux_sym_2842 aux_sym_4992 aux_sym_7572 aux_sym_1624
  have common := s.common l
  have aux_sym_9720 := s.aux_sym_9720 l c aux_sym_7572 aux_sym_1624
  have aux_sym_8654 := s.aux_sym_8654 l c s.fld_1874
  have aux_sym_10674 := s.aux_sym_10674 l c aux_sym_2842 aux_sym_7572 aux_sym_8654
  have aux_sym_8082 := s.aux_sym_8082 l aux_sym_1624 aux_sym_6452 aux_sym_10674
  have evaluation := s.evaluation l
  have aux_sym_9675 := s.aux_sym_9675 l
  have aux_sym_4199 := s.aux_sym_4199 l p evaluation
  have aux_sym_9955 := s.aux_sym_9955 l aux_sym_2842 aux_sym_7572 aux_sym_1624 aux_sym_10674 aux_sym_9675 aux_sym_4199
  have aux_sym_4093 := s.aux_sym_4093 l aux_sym_1624 aux_sym_8654 aux_sym_8082 aux_sym_9955 s.aux_sym_3118 s.aux_sym_5803
  have dual := s.dual l aux_sym_1624 aux_sym_8654 aux_sym_10674 aux_sym_4093
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l aux_sym_7572 diamond
  have aux_sym_9632 := s.aux_sym_9632 l c aux_sym_7572
  have aux_sym_4485 := s.aux_sym_4485 l aux_sym_1624 aux_sym_9632
  have aux_sym_1268 := s.aux_sym_1268 l
  have aux_sym_1577 := s.aux_sym_1577 l
  have star := s.star l aux_sym_8654 dual aux_sym_4485 aux_sym_1268 aux_sym_1577
  have aux_sym_3993 := s.aux_sym_3993 l aux_sym_1577
  have aux_sym_2378 := s.aux_sym_2378 l aux_sym_1624 aux_sym_6452 aux_sym_1577 star
  have deep := s.deep l w aux_sym_1624 aux_sym_9720 aux_sym_4093 aux_sym_1577 aux_sym_3993 aux_sym_2378
  have aux_sym_1944 := s.aux_sym_1944 l c aux_sym_8654 aux_sym_1577
  have core := s.core l c common aux_sym_4992 aux_sym_1624 aux_sym_6452 aux_sym_10674 lowerBound aux_sym_1577 deep aux_sym_1944
  have aux_sym_7847 := s.aux_sym_7847 l common aux_sym_1624 aux_sym_6452 aux_sym_10674 aux_sym_8082 evaluation aux_sym_9675 aux_sym_1577
  have limit := s.limit s.fld_1874
  have positivity := s.positivity l aux_sym_1624 aux_sym_8654 aux_sym_10674 aux_sym_8082 aux_sym_9955 s.aux_sym_5803 aux_sym_4093 dual
    aux_sym_1577 core aux_sym_7847 limit
  exact positivity

end aux_sym_116
end aux_sym_5167.aux_sym_7962
