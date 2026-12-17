import Proofs.Topology.SubgroupComplexEventuallyDefs
import Proofs.General.AuxLemmas772
import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open Order aux_sym_279

def AuxNs1947 {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def AuxNs3684 {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def integralComplexDerivDef_3 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → ComplexDerivNormStruct2 G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → AuxNs3684 c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def complexEventuallyNhdsDef_20 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → ComplexDerivNormStruct2 G C π c w μ a u → C.mvpolyComplexContinuousDef β e σ r₀ →
  (∀ i, AuxNs1947 G π (σ i) (AuxNs3684 c (m i))) → (∀ c, b = some c → c ∈ aux_decl_388 C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |aux_decl_543 (fun t => ⇑(∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.aux_sym_377 * aux_decl_543 (fun t v => √(aux_sym_2369 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), w x) t) * ‖v‖) b r

def complexOptionSumDef_5 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), aux_decl_860 G C π c s L →
  C.auxDef_8461 L δ → C.mvpolyComplexContinuousDef β e σ r₀ → (∀ i, AuxNs1947 G π (σ i) (AuxNs3684 c (m i))) → |∑ i, m i| ≤ 2 * δ

def complexDef_21 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.mvpolyEvalDef_9 →
  AuxNs186 G π C.Ω → AuxStruct220 c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.AuxNs627 ψ → C.AuxNs627 L →
  complexNormExpDef_24 C π s L → (∃ t ∉ aux_decl_388 C, complexDef_156 C π s (aux_sym_283 t)) →
  (∀ σ a, C.auxDef_9398 σ → complexEventuallyNhdsDef_13 σ ψ a → AuxNs1947 G π σ (AuxNs3684 c (-a))) → C.aux_sym_327 ψ ≤ 2 * C.aux_sym_327 L

def complexFrequentlyFilterDef_2 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (i k : ℕ) (V : aux_sym_2191 (A.AuxNs345 i) k)
  (L : A.AuxNs345 i → ℝ) (c : ℝ), V.auxDef_10289 → V.AuxNs179 L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h))) →
    ∃ f : A.Z → ℂ, complexNormExpDef_24 V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def complexContinuousDistDef_3 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), AuxNs186 G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  AuxNs1947 G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def convexComplexEventuallyDef : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), AuxNs186 G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, AuxNs1947 G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def complexContinuousDef : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def convexComplexDerivDef : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : AuxStruct22 n → X) (O : Set (AuxStruct22 n)) (h : AuxStruct22 n → ℂ), AuxNs186 G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    AuxNs1947 G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : AuxStruct22 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def auxDef_12769 {X : Type} {n : ℕ} (T : AuxNs444 X n) (ζ : ℂ → AuxStruct22 n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.aux_sym_94

def complexSumProdDef_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (T : AuxNs444 X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → AuxStruct22 n), U.auxDef_10289 → T.AuxNs6217 U → T.AuxNs202 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → auxDef_12769 T ζ →
    U.auxDef_9398 (T.ι ∘ ζ) ∧ complexEventuallyNhdsDef_13 (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def complexFrequentlyNhdsDef : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (T : Fin N → AuxNs444 X n),
  U.auxDef_10289 → AuxNs295 U T → ∃ h, U.AuxNs3221 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.auxDef_9398 σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, auxDef_12769 (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def distProdDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X) (T : AuxNs444 X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.auxDef_10289 → T.AuxNs6217 U → T.AuxNs202 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.auxDef_11063 U θ →
  ∀ h_step_10285 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, auxDef_12769 T ζ → ζ 0 ∈ ball h_step_10285 ρ →
    A.AuxNs407 (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def prodDef_14 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X)
  (T : Fin N → AuxNs444 X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.auxDef_10289 → AuxNs295 U T →
  (∀ γ, (T γ).AuxNs202 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.auxDef_11063 U θ → A.auxDef_1181 U θ

def continuousProdDef : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X)
  (T : Fin N → AuxNs444 X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.auxDef_10289 → AuxNs295 U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).AuxNs202 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).aux_sym_72 Λ ∧
    (T γ).AuxNs202 κ fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ) → A.auxDef_11063 U θ → A.auxDef_10442 U κ Λ

end aux_sym_5167.aux_sym_7962.AuxNs896
