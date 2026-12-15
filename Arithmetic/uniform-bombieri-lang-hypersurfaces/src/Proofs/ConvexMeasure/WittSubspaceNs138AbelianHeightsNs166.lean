import Proofs.CoreArithmetic.MilnorWoodTowerConstants
import Proofs.CoreArithmetic.OrderCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2 matrixNormSumDef)
open Order MatrixLinearNs110

def AbelianHeightsNs166 {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def ConvexMeasureNs1152 {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def IsContLtPred : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → ConvexMeasureStruct26 G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → ConvexMeasureNs1152 c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def IsAbsEventuallyPred6 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → ConvexMeasureStruct26 G C π c w μ a u → C.IsConvexMeasurePropPred2 β e σ r₀ →
  (∀ i, AbelianHeightsNs166 G π (σ i) (ConvexMeasureNs1152 c (m i))) → (∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |core_arithmetic_prop_lem_648 (fun t => ⇑(∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.deg_ne_lem * core_arithmetic_prop_lem_648 (fun t v => √(derivDef_38 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), w x) t) * ‖v‖) b r

def IsAbsSumLePred34 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsMatrixLinearExistsPred468 G C π c s L →
  C.IsMvpolyPolyLogExistsPred16 L δ → C.IsConvexMeasurePropPred2 β e σ r₀ → (∀ i, AbelianHeightsNs166 G π (σ i) (ConvexMeasureNs1152 c (m i))) → |∑ i, m i| ≤ 2 * δ

def IsConvexMeasureExistsPred8 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.IsMvpolyPolyAbsNeZeroPred2 →
  MatrixLinearNs54 G π C.Ω → AbsStruct70 c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.ConvexMeasureAlgebraNs ψ → C.ConvexMeasureAlgebraNs L →
  IsExpNormSumExistsPred2 C π s L → (∃ t ∉ InjMvpolyPolyStruct C, IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)) →
  (∀ σ a, C.IsMvpolyPolyCoeffEqZeroPred2 σ → IsLogNormAbsEventuallyPred σ ψ a → AbelianHeightsNs166 G π σ (ConvexMeasureNs1152 c (-a))) → C.degree_2 ψ ≤ 2 * C.degree_2 L

def ConvexMeasureStruct122 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstants X) (i k : ℕ) (V : MatrixLinearNs626 (A.CoreArithmeticNs172 i) k)
  (L : A.CoreArithmeticNs172 i → ℝ) (c : ℝ), V.IsMatrixLinearEqPred1430 → V.MatrixLinearNs48 L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 (L ∘ A.matrix_linear_eq_lem_192 h))) →
    ∃ f : A.Z → ℂ, IsExpNormSumExistsPred2 V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def ContStruct2 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), MatrixLinearNs54 G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  AbelianHeightsNs166 G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def ContConvexStruct : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), MatrixLinearNs54 G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, AbelianHeightsNs166 G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def ContAbsStruct : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def IsDiffOnDiffContEventuallyPred : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : Space2 n → X) (O : Set (Space2 n)) (h : Space2 n → ℂ), MatrixLinearNs54 G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    AbelianHeightsNs166 G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : Space2 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def IsConvexMeasureEventuallyPred28 {X : Type} {n : ℕ} (T : ArtinGaloisNs88 X n) (ζ : ℂ → Space2 n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2

def IsAnalyticOrderSumProdEqPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (T : ArtinGaloisNs88 X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → Space2 n), U.IsMatrixLinearEqPred1430 → T.ConvexMeasureNs1992 U → T.SchemesCurvesNs26 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → IsConvexMeasureEventuallyPred28 T ζ →
    U.IsMvpolyPolyCoeffEqZeroPred2 (T.ι ∘ ζ) ∧ IsLogNormAbsEventuallyPred (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def IsConvexMeasureFrequentlyPred : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (T : Fin N → ArtinGaloisNs88 X n),
  U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T → ∃ h, U.MatrixLinearNs1264 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, IsConvexMeasureEventuallyPred28 (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def IsAnalyticOrderProdExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X) (T : ArtinGaloisNs88 X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.IsMatrixLinearEqPred1430 → T.ConvexMeasureNs1992 U → T.SchemesCurvesNs26 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.IsCoreArithmeticIffPred86 U θ →
  ∀ h_step_hyp_11688 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, IsConvexMeasureEventuallyPred28 T ζ → ζ 0 ∈ ball h_step_hyp_11688 ρ →
    A.CoreArithmeticNs206 (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def IsProdEqPred4 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X)
  (T : Fin N → ArtinGaloisNs88 X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T →
  (∀ γ, (T γ).SchemesCurvesNs26 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.IsCoreArithmeticIffPred86 U θ → A.IsCoreArithmeticFrequentlyPred U θ

def IsContProdEqPred : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X)
  (T : Fin N → ArtinGaloisNs88 X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).SchemesCurvesNs26 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).IdealSuppSchemeStruct Λ ∧
    (T γ).SchemesCurvesNs26 κ fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ) → A.IsCoreArithmeticIffPred86 U θ → A.IsMatrixLinearEqZeroPred38 U κ Λ

end Arithmetic2.MilnorWood.WittSubspaceNs138
