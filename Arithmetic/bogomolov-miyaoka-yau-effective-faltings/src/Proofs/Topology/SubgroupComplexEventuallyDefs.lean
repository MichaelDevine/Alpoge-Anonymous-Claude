import Proofs.Convex.ConvexMeasureIntegralDefs2

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open Order

structure AuxStruct14 (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : AuxNs186 G π univ
  N : ℕ → Subgroup G
  residual : subgroupEventuallyFilterDef N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [aux_sym_2198 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  fld_912 : AuxStruct220 c
  aux_sym_5559 : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] AuxStruct14.grp AuxStruct14.top AuxStruct14.act AuxStruct14.aux_sym_2198

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def aux_sym_2191.auxDef_9398 (U : aux_sym_2191 X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def aux_sym_2191.AuxNs324 (U : aux_sym_2191 X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : aux_sym_2191 Y 1) (ι : Y → X),
  C.auxDef_10289 → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.AuxNs3221 fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace AuxStruct14
variable (A : AuxStruct14 X)

abbrev AuxNs345 (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.AuxNs345 j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def aux_sym_302 {i j : ℕ} (h : i ≤ j) : A.AuxNs345 j → A.AuxNs345 i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def AuxNs407 (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def auxDef_9381 (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def auxDef_70 (U : aux_sym_2191 X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.auxDef_9398 σ → complexEventuallyNhdsDef_13 σ ψ a → A.AuxNs407 σ (A.auxDef_9381 (-a))

def auxDef_11063 (U : aux_sym_2191 X n) (θ : X → ℝ) : Prop := ∀ σ a, U.auxDef_9398 σ → complexEventuallyNhdsDef_13 σ θ a → A.AuxNs407 σ fun g => g = 1 ↔ a = 0

def continuousDef_28 (U : aux_sym_2191 X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : aux_sym_2191 Y 1) (ι : Y → A.Z),
  C.auxDef_10289 → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.AuxNs3221 fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def auxDef_1181 (U : aux_sym_2191 X n) (θ : X → ℝ) : Prop := ∃ h, U.AuxNs3221 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).auxDef_9398 σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    complexEventuallyNhdsDef_13 σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def auxDef_10442 (U : aux_sym_2191 X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).aux_decl_76 (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).aux_decl_379 ((κ + Λ) ∘ A.proj j)

def AuxNs203 (U : aux_sym_2191 X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : aux_sym_2191 (A.AuxNs345 i) (k + 1)) (L : A.AuxNs345 i → ℝ)
  (c : ℝ), V.auxDef_10289 → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.AuxNs3221 fun x => U.p (A.proj i x) l) → V.AuxNs179 L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.aux_sym_302 h)).aux_decl_379 (L ∘ A.aux_sym_302 h))) →
    ∃ᶠ l in aux_sym_51 k, (V.aux_sym_215 l).aux_sym_327 (ψ ∘ A.proj i) ≤ 2 * (V.aux_sym_215 l).aux_sym_327 L

end AuxStruct14

def AuxNs3762 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : aux_sym_2191 X n), U.AuxNs151 (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  AuxNs186 (A.N j) (Quotient.mk'' : A.Z → A.AuxNs345 j) univ ∧
  (∀ g : A.G, ∃ e : A.AuxNs345 j ≃ₜ A.AuxNs345 j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.aux_sym_302 h = A.proj j ∧ IsCoveringMap (A.aux_sym_302 h) ∧
    ∀ (n : ℕ) (V : aux_sym_2191 (A.AuxNs345 i) n), V.AuxNs151 (A.aux_sym_302 h) ((A.N j).relIndex (A.N i))

def continuousDef_12 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 →
  (∀ σ, U.auxDef_9398 σ → (∀ f, U.AuxNs3221 f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.AuxNs179 φ → ∃ a : ℤ, complexEventuallyNhdsDef_13 σ φ a) ∧
    ∀ φ, U.AuxNs627 φ → ∃ a, complexEventuallyNhdsDef_13 σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : aux_sym_2191 Y k) (ι : Y → X), V.mvpolyEvalDef_9 → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.AuxNs3221 fun y => U.p (ι y) i) → (∀ σ, V.auxDef_9398 σ → U.auxDef_9398 (ι ∘ σ)) ∧
      (∀ f, U.AuxNs3221 f → V.AuxNs3221 (f ∘ ι)) ∧ (∀ B, U.AuxNs670 B → V.AuxNs670 (B ∘ ι)) ∧
      ∀ φ, U.AuxNs627 φ → V.AuxNs627 (φ ∘ ι)

def auxDef_7614 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X) (ψ : X → ℝ),
  U.mvpolyEvalDef_9 → U.AuxNs627 ψ → A.auxDef_70 U ψ → A.AuxNs203 U ψ

def auxDef_7180 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (A : AuxStruct14 X) (θ : X → ℝ),
  U.mvpolyEvalDef_9 → U.AuxNs627 θ → A.auxDef_11063 U θ → U.AuxNs324 θ → A.continuousDef_28 U

end aux_sym_5167.aux_sym_7962
