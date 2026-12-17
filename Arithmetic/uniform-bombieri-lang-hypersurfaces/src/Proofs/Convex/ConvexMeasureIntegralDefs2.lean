import Proofs.Measure.MeasureComplexFrequently
import Proofs.Measure.MeasurableMeasureIntegrable54

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section h_step_40219
variable {X Z T : Type} {n d : ℕ}

structure AuxNs186 [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def AuxNs163 (S : Finset (Fin d)) (y : AuxStruct22 d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def complexEventuallyNhdsDef_12 [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure AuxNs6084 (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → AuxStruct22 d
  principal : AuxNs186 G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : subgroupEventuallyFilterDef N
  F : ℕ → AuxNs1691 d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [aux_sym_2198 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  fld_912 : AuxStruct220 c
  aux_sym_5559 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → AuxNs163 S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] AuxNs6084.grp AuxNs6084.top AuxNs6084.act AuxNs6084.aux_sym_2198

def aux_sym_134 (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def complexDef_156 (U : aux_sym_2191 X n) (π : Z → X) (s : Z → ℂ) (ξ : AuxStruct22 n) : Prop := ∀ x ∈ U.aux_sym_124 ξ, ∃ z, π z = x ∧ s z ≠ 0

def aux_decl_707 (Δ : MvPolynomial (Fin n) ℂ) (K : Set (AuxStruct22 n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def aux_sym_283 (t : ℂ) : AuxStruct22 1 := fun _ => t

def aux_decl_388 (C : aux_sym_2191 X 1) : Set ℂ := {b | MvPolynomial.eval (aux_sym_283 b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def aux_decl_654 (C : aux_sym_2191 X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = aux_sym_283 t

def complexNormExpDef_24 (U : aux_sym_2191 X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).aux_sym_8435 s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def AuxNs6084.auxDef_10329 (A : AuxNs6084 d) (y : X → AuxStruct22 d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  AuxNs186 A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure aux_decl_860 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  aux_sym_10485 : C.mvpolyEvalDef_9
  principal : AuxNs186 G π C.Ω
  fld_912 : AuxStruct220 c
  aux_sym_5559 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  aux_sym_1052 : complexNormExpDef_24 C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, complexDef_156 C π s ξ

structure aux_decl_937 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / aux_sym_134 π s (π z))
  smooth : ∀ O τ b, aux_decl_654 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure ComplexDerivNormStruct2 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, aux_decl_654 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = aux_sym_2369 (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |complexDerivDef_37 (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end h_step_40219

def eventuallyNhdsFinsetDef : Prop := ∀ (d : ℕ) (B : SubgroupFinsetStruct d),
  ∃ K : {y : AuxStruct22 d // Function.Injective y} → {y : AuxStruct22 d // Function.Injective y} → B.G, auxDef_7880 K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : AuxStruct22 d // Function.Injective y} × ℝ → B.T,
      (∀ x, AuxNs163 S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def auxDef_868 : Prop := ∀ d : ℕ, Nonempty (AuxNs6084 (d + 2))

def complexEventuallyNhdsDef_22 : Prop := ∀ (d : ℕ) (A : AuxNs6084 (d + 2)) (Y : ℂ → AuxStruct22 (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  complexEventuallyNhdsDef_13 Y (fun y => Real.log (aux_sym_1914 y)) a → complexEventuallyNhdsDef_12 A.G A.q A.c Y (-a)

def auxDef_6483 : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → AuxStruct22 d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : AuxNs1691 d) (n : ℕ) (U : aux_sym_2191 X n), U.AuxNs151 (E.proj y) E.deg) ∧
  ∀ A : AuxNs6084 d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.auxDef_10329 y π ι

def convexMvpolyEventuallyDef : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : aux_sym_2191 X n) (π : Z → X), U.mvpolyEvalDef_9 → AuxNs186 G π U.Ω →
  (∀ O : Set (AuxStruct22 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.aux_sym_377 → AuxStruct22 n → Z, (∀ i, (U.pull π).auxDef_2664 O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.aux_sym_124 ξ)) ∧
  (∀ O τ, (U.pull π).auxDef_2664 O τ → U.auxDef_2664 O (π ∘ τ) ∧ (∀ g : G, (U.pull π).auxDef_2664 O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).auxDef_2664 O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).auxDef_2664 O τ → (U.pull π).auxDef_2664 O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def AuxNs1607 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (L : X → ℝ), U.auxDef_10289 →
  U.AuxNs179 L → ∃ (K : Set (AuxStruct22 n)) (C : ℝ), aux_decl_707 U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.AuxNs151 π e → 0 ≤ b → ∀ f ∈ (U.pull π).aux_decl_379 (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).aux_sym_124 ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def auxDef_5269 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (AuxStruct22 n)), aux_decl_707 Δ K →
  ∃ (K' : Set (AuxStruct22 n)) (C : ℝ), aux_decl_707 Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n)
    (V : Submodule ℂ (X → ℂ)), U.mvpolyEvalDef_9 → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.aux_sym_8435 f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.aux_sym_124 ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.aux_sym_377 * ‖f x‖ ^ 2

def AuxNs370 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : aux_sym_2191 X n) (π : Z → X) (L : X → ℝ) (K : Set (AuxStruct22 n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.mvpolyEvalDef_9 →
  AuxNs186 G π U.Ω → ContinuousOn L U.Ω → aux_decl_707 U.Δ K → 0 < c → (∀ j, (U.pull π).aux_sym_8435 (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, complexNormExpDef_24 U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def auxDef_6821 : Prop := ∀ (n d : ℕ) (A : AuxNs6084 d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : aux_sym_2191 X n) (y : X → AuxStruct22 d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.auxDef_10289 →
  Continuous y → (∀ x, Function.Injective (y x)) → A.auxDef_10329 y π ι → U.AuxNs179 L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).aux_decl_379 (L ∘ (A.F j).proj y))) →
    ∃ f, complexNormExpDef_24 U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def AuxNs4317 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : aux_sym_2191 X n) (π : Z → X) (s : Z → ℂ), U.auxDef_10289 → AuxNs186 G π U.Ω → (U.pull π).aux_sym_8435 s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ complexDef_156 U π s ξ

def convexMvpolyPolyDef : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : aux_sym_2191 X 1) (π : Z → X), C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (aux_sym_283 t) C.Δ) ∧ (aux_decl_388 C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (aux_decl_388 C)ᶜ → ∃ τ : Fin C.aux_sym_377 → ℂ → Z, (∀ i, aux_decl_654 (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.aux_sym_124 (aux_sym_283 t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, aux_decl_654 (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, aux_decl_654 (C.pull π) O τ → (∀ g : G, aux_decl_654 (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, aux_decl_654 (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, complexNormExpDef_24 C π s L → ContinuousOn L C.Ω → aux_decl_738 O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, aux_sym_134 π s (π (τ t)) = complexNormSumDef_5 (fun (g : G) t => s (g⁻¹ • τ t)) t

def complexDef_460 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : aux_sym_2191 X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → C.AuxNs627 L →
  complexNormExpDef_24 C π s L → (∃ t ∉ aux_decl_388 C, complexDef_156 C π s (aux_sym_283 t)) → {t | ¬complexDef_156 C π s (aux_sym_283 t)}.Finite

def auxDef_134 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (B : Set ℂ), C.mvpolyEvalDef_9 → B.Finite →
  ∃ Δ, aux_sym_2191.mvpolyEvalDef_9 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.AuxNs3221 f → aux_sym_2191.AuxNs3221 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.AuxNs627 φ →
      aux_sym_2191.AuxNs627 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ aux_sym_2191.aux_sym_327 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.aux_sym_327 φ

def AuxStruct2 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), aux_decl_860 G C π c s L →
    ∃ u, aux_decl_937 G C π c s t₀ u

def complexLogDef : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  aux_decl_860 G C π c s L → aux_decl_937 G C π c s t₀ u → ∃ μ a, ComplexDerivNormStruct2 G C π c (fun x => Real.log (aux_sym_134 π s x)) μ a u

def complexContinuousSumDef : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → ComplexDerivNormStruct2 G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), w x) (aux_decl_388 C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x) (aux_decl_388 C)ᶜ ∧ ∀ t ∉ aux_decl_388 C,
      aux_sym_2369 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), w x) t = ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), μ x ∧
      2 * Real.pi * |complexDerivDef_37 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x) t| ≤ ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), μ x

def integralComplexDerivDef_11 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → ComplexDerivNormStruct2 G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def integralComplexDerivDef_6 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.mvpolyComplexContinuousDef β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ aux_decl_388 C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    aux_decl_543 (fun t v => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => complexOptionDef_17 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def auxDef_186 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.mvpolyEvalDef_9 → AuxNs186 G π C.Ω → ComplexDerivNormStruct2 G C π c w μ a u → C.mvpolyComplexContinuousDef β e σ r₀ →
  (∀ i, complexEventuallyNhdsDef_12 G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ aux_decl_388 C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |aux_decl_543 (fun t => ⇑(∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.aux_sym_377 * aux_decl_543 (fun t v => √(aux_sym_2369 (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), w x) t) * ‖v‖) b r

def complexOptionSumDef : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : aux_sym_2191 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), aux_decl_860 G C π c s L →
  C.auxDef_8461 L δ → C.mvpolyComplexContinuousDef β e σ r₀ → (∀ i, complexEventuallyNhdsDef_12 G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def auxDef_3550 : Prop := ∀ (d : ℕ) (A : AuxNs6084 (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : aux_sym_2191 X 1) (y : X → AuxStruct22 (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.mvpolyEvalDef_9 → C.continuousDef_25 y → A.auxDef_10329 y π ι → C.AuxNs627 L → complexNormExpDef_24 C π s L → (∃ t ∉ aux_decl_388 C, complexDef_156 C π s (aux_sym_283 t)) →
    C.aux_sym_327 (aux_sym_18 y) ≤ 2 * C.aux_sym_327 L

def auxDef_5176 : Prop := ∀ (d : ℕ) (A : AuxNs6084 (d + 2)), aux_decl_562 A.F

end aux_sym_5167.aux_sym_7962.Order
