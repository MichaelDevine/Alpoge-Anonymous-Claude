import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs
import Proofs.ConvexMeasure.OrderDeriv38

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

section h_step_hyp_45562
variable {X Z T : Type} {n d : ℕ}

structure MatrixLinearNs54 [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def CoreArithmeticNs82 (S : Finset (Fin d)) (y : Space2 d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def IsConvexMeasurePropPred12 [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure ConvexMeasureNs1960 (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → Space2 d
  principal : MatrixLinearNs54 G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : IsCoreArithmeticEventuallyPred N
  F : ℕ → MatrixLinearNs654 d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [polynomial_rings_eq_of_mvpoly_poly_lem_238 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  val_fld_2056 : AbsStruct70 c
  matrix_eq_lem_1508 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → CoreArithmeticNs82 S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] ConvexMeasureNs1960.grp ConvexMeasureNs1960.top ConvexMeasureNs1960.act ConvexMeasureNs1960.polynomial_rings_eq_of_mvpoly_poly_lem_238

def matrix_linear_eq_lem_60 (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def IsMvpolyPolyExistsPred84 (U : MatrixLinearNs626 X n) (π : Z → X) (s : Z → ℂ) (ξ : Space2 n) : Prop := ∀ x ∈ U.abs_le_lem_6 ξ, ∃ z, π z = x ∧ s z ≠ 0

def IsMvpolyPolyCompactNeZeroPred (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space2 n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def IsConvexMeasureExistsPred2 (t : ℂ) : Space2 1 := fun _ => t

def InjMvpolyPolyStruct (C : MatrixLinearNs626 X 1) : Set ℂ := {b | MvPolynomial.eval (IsConvexMeasureExistsPred2 b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def MatrixStruct46 (C : MatrixLinearNs626 X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = IsConvexMeasureExistsPred2 t

def IsExpNormSumExistsPred2 (U : MatrixLinearNs626 X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).ComplexAnalyticNs154 s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def ConvexMeasureNs1960.IsConvexMeasureMemPred8 (A : ConvexMeasureNs1960 d) (y : X → Space2 d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  MatrixLinearNs54 A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure IsMatrixLinearExistsPred468 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  MatrixLinearNs2798 : C.IsMvpolyPolyAbsNeZeroPred2
  principal : MatrixLinearNs54 G π C.Ω
  val_fld_2056 : AbsStruct70 c
  matrix_eq_lem_1508 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  sum_le_lem_116 : IsExpNormSumExistsPred2 C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, IsMvpolyPolyExistsPred84 C π s ξ

structure IsAbelianHeightsPropPred28 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / matrix_linear_eq_lem_60 π s (π z))
  smooth : ∀ O τ b, MatrixStruct46 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure ConvexMeasureStruct26 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, MatrixStruct46 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = derivDef_38 (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |derivDef_116 (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end h_step_hyp_45562

def IsInjEventuallyPred : Prop := ∀ (d : ℕ) (B : CoreArithmeticStruct6 d),
  ∃ K : {y : Space2 d // Function.Injective y} → {y : Space2 d // Function.Injective y} → B.G, IsCoreArithmeticNeZeroPred26 K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : Space2 d // Function.Injective y} × ℝ → B.T,
      (∀ x, CoreArithmeticNs82 S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def IsTensorLiouvilleExistsPred : Prop := ∀ d : ℕ, Nonempty (ConvexMeasureNs1960 (d + 2))

def IsLogInjEventuallyPred : Prop := ∀ (d : ℕ) (A : ConvexMeasureNs1960 (d + 2)) (Y : ℂ → Space2 (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  IsLogNormAbsEventuallyPred Y (fun y => Real.log (matrixNormSumDef y)) a → IsConvexMeasurePropPred12 A.G A.q A.c Y (-a)

def IsConvexMeasureExistsPred68 : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → Space2 d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : MatrixLinearNs654 d) (n : ℕ) (U : MatrixLinearNs626 X n), U.AbelianHeightsNs8 (E.proj y) E.deg) ∧
  ∀ A : ConvexMeasureNs1960 d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.IsConvexMeasureMemPred8 y π ι

def IsMvpolyPolyConvexEventuallyPred : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : MatrixLinearNs626 X n) (π : Z → X), U.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π U.Ω →
  (∀ O : Set (Space2 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.deg_ne_lem → Space2 n → Z, (∀ i, (U.pull π).IsDiffOnDiffMemPred O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.abs_le_lem_6 ξ)) ∧
  (∀ O τ, (U.pull π).IsDiffOnDiffMemPred O τ → U.IsDiffOnDiffMemPred O (π ∘ τ) ∧ (∀ g : G, (U.pull π).IsDiffOnDiffMemPred O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).IsDiffOnDiffMemPred O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).IsDiffOnDiffMemPred O τ → (U.pull π).IsDiffOnDiffMemPred O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def PolynomialRingsNs518 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (L : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.MatrixLinearNs48 L → ∃ (K : Set (Space2 n)) (C : ℝ), IsMvpolyPolyCompactNeZeroPred U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.AbelianHeightsNs8 π e → 0 ≤ b → ∀ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).abs_le_lem_6 ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def IsMvpolyPolyFinrankExistsPred48 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space2 n)), IsMvpolyPolyCompactNeZeroPred Δ K →
  ∃ (K' : Set (Space2 n)) (C : ℝ), IsMvpolyPolyCompactNeZeroPred Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n)
    (V : Submodule ℂ (X → ℂ)), U.IsMvpolyPolyAbsNeZeroPred2 → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.ComplexAnalyticNs154 f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.abs_le_lem_6 ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.deg_ne_lem * ‖f x‖ ^ 2

def WittSubspaceNs58 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : MatrixLinearNs626 X n) (π : Z → X) (L : X → ℝ) (K : Set (Space2 n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 →
  MatrixLinearNs54 G π U.Ω → ContinuousOn L U.Ω → IsMvpolyPolyCompactNeZeroPred U.Δ K → 0 < c → (∀ j, (U.pull π).ComplexAnalyticNs154 (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, IsExpNormSumExistsPred2 U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def MvpolyPolyStruct182 : Prop := ∀ (n d : ℕ) (A : ConvexMeasureNs1960 d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : MatrixLinearNs626 X n) (y : X → Space2 d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.IsMatrixLinearEqPred1430 →
  Continuous y → (∀ x, Function.Injective (y x)) → A.IsConvexMeasureMemPred8 y π ι → U.MatrixLinearNs48 L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).core_arithmetic_eq_lem_244 (L ∘ (A.F j).proj y))) →
    ∃ f, IsExpNormSumExistsPred2 U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def ArtinGaloisNs1996 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : MatrixLinearNs626 X n) (π : Z → X) (s : Z → ℂ), U.IsMatrixLinearEqPred1430 → MatrixLinearNs54 G π U.Ω → (U.pull π).ComplexAnalyticNs154 s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ IsMvpolyPolyExistsPred84 U π s ξ

def MvpolyPolyConvexStruct : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : MatrixLinearNs626 X 1) (π : Z → X), C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ) ∧ (InjMvpolyPolyStruct C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (InjMvpolyPolyStruct C)ᶜ → ∃ τ : Fin C.deg_ne_lem → ℂ → Z, (∀ i, MatrixStruct46 (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, MatrixStruct46 (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, MatrixStruct46 (C.pull π) O τ → (∀ g : G, MatrixStruct46 (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, MatrixStruct46 (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, IsExpNormSumExistsPred2 C π s L → ContinuousOn L C.Ω → ComplexAnalyticStruct8 O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, matrix_linear_eq_lem_60 π s (π (τ t)) = normSumDef_10 (fun (g : G) t => s (g⁻¹ • τ t)) t

def AbsStruct86 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : MatrixLinearNs626 X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → C.ConvexMeasureAlgebraNs L →
  IsExpNormSumExistsPred2 C π s L → (∃ t ∉ InjMvpolyPolyStruct C, IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)) → {t | ¬IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)}.Finite

def IsWittSubspaceExistsPred2 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (B : Set ℂ), C.IsMvpolyPolyAbsNeZeroPred2 → B.Finite →
  ∃ Δ, MatrixLinearNs626.IsMvpolyPolyAbsNeZeroPred2 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.MatrixLinearNs1264 f → MatrixLinearNs626.MatrixLinearNs1264 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.ConvexMeasureAlgebraNs φ →
      MatrixLinearNs626.ConvexMeasureAlgebraNs ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ MatrixLinearNs626.degree_2 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.degree_2 φ

def IsSubadditiveTensorNorm : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), IsMatrixLinearExistsPred468 G C π c s L →
    ∃ u, IsAbelianHeightsPropPred28 G C π c s t₀ u

def IsLogExistsPred : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  IsMatrixLinearExistsPred468 G C π c s L → IsAbelianHeightsPropPred28 G C π c s t₀ u → ∃ μ a, ConvexMeasureStruct26 G C π c (fun x => Real.log (matrix_linear_eq_lem_60 π s x)) μ a u

def IsContSumLePred : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → ConvexMeasureStruct26 G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), w x) (InjMvpolyPolyStruct C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x) (InjMvpolyPolyStruct C)ᶜ ∧ ∀ t ∉ InjMvpolyPolyStruct C,
      derivDef_38 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), w x) t = ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), μ x ∧
      2 * Real.pi * |derivDef_116 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x) t| ≤ ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), μ x

def IsContLtPred4 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → ConvexMeasureStruct26 G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def ContSumIntegralStruct : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.IsConvexMeasurePropPred2 β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    core_arithmetic_prop_lem_648 (fun t v => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => convexMeasureDef_864 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def IsAbsEventuallyPred : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.IsMvpolyPolyAbsNeZeroPred2 → MatrixLinearNs54 G π C.Ω → ConvexMeasureStruct26 G C π c w μ a u → C.IsConvexMeasurePropPred2 β e σ r₀ →
  (∀ i, IsConvexMeasurePropPred12 G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ InjMvpolyPolyStruct C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |core_arithmetic_prop_lem_648 (fun t => ⇑(∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.deg_ne_lem * core_arithmetic_prop_lem_648 (fun t v => √(derivDef_38 (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), w x) t) * ‖v‖) b r

def IsAbsSumLePred6 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : MatrixLinearNs626 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsMatrixLinearExistsPred468 G C π c s L →
  C.IsMvpolyPolyLogExistsPred16 L δ → C.IsConvexMeasurePropPred2 β e σ r₀ → (∀ i, IsConvexMeasurePropPred12 G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def IsPolynomialRingsExistsPred120 : Prop := ∀ (d : ℕ) (A : ConvexMeasureNs1960 (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : MatrixLinearNs626 X 1) (y : X → Space2 (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.IsMvpolyPolyAbsNeZeroPred2 → C.IsContInjEqZeroPred y → A.IsConvexMeasureMemPred8 y π ι → C.ConvexMeasureAlgebraNs L → IsExpNormSumExistsPred2 C π s L → (∃ t ∉ InjMvpolyPolyStruct C, IsMvpolyPolyExistsPred84 C π s (IsConvexMeasureExistsPred2 t)) →
    C.degree_2 (IsSuppAbsLePred y) ≤ 2 * C.degree_2 L

def IsConvexMeasureEqPred92 : Prop := ∀ (d : ℕ) (A : ConvexMeasureNs1960 (d + 2)), IsCoreArithmeticPropPred16 A.F

end Arithmetic2.MilnorWood.Order
