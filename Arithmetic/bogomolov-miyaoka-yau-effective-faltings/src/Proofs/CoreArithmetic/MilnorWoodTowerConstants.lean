import Proofs.ConvexMeasure.OrderMatrixLinearNs54

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)
open Order

structure TowerConstants (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : MatrixLinearNs54 G π univ
  N : ℕ → Subgroup G
  residual : IsCoreArithmeticEventuallyPred N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [polynomial_rings_eq_of_mvpoly_poly_lem_238 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  val_fld_2056 : AbsStruct70 c
  matrix_eq_lem_1508 : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] TowerConstants.grp TowerConstants.top TowerConstants.act TowerConstants.polynomial_rings_eq_of_mvpoly_poly_lem_238

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def MatrixLinearNs626.IsMvpolyPolyCoeffEqZeroPred2 (U : MatrixLinearNs626 X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def MatrixLinearNs626.ArtinGaloisNs68 (U : MatrixLinearNs626 X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : MatrixLinearNs626 Y 1) (ι : Y → X),
  C.IsMatrixLinearEqPred1430 → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.MatrixLinearNs1264 fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace TowerConstants
variable (A : TowerConstants X)

abbrev CoreArithmeticNs172 (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.CoreArithmeticNs172 j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def matrix_linear_eq_lem_192 {i j : ℕ} (h : i ≤ j) : A.CoreArithmeticNs172 j → A.CoreArithmeticNs172 i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def CoreArithmeticNs206 (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def IsCoreArithmeticExistsPred350 (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def MatrixLinearStruct6 (U : MatrixLinearNs626 X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.IsMvpolyPolyCoeffEqZeroPred2 σ → IsLogNormAbsEventuallyPred σ ψ a → A.CoreArithmeticNs206 σ (A.IsCoreArithmeticExistsPred350 (-a))

def IsCoreArithmeticIffPred86 (U : MatrixLinearNs626 X n) (θ : X → ℝ) : Prop := ∀ σ a, U.IsMvpolyPolyCoeffEqZeroPred2 σ → IsLogNormAbsEventuallyPred σ θ a → A.CoreArithmeticNs206 σ fun g => g = 1 ↔ a = 0

def ContStruct12 (U : MatrixLinearNs626 X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : MatrixLinearNs626 Y 1) (ι : Y → A.Z),
  C.IsMatrixLinearEqPred1430 → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.MatrixLinearNs1264 fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def IsCoreArithmeticFrequentlyPred (U : MatrixLinearNs626 X n) (θ : X → ℝ) : Prop := ∃ h, U.MatrixLinearNs1264 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).IsMvpolyPolyCoeffEqZeroPred2 σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    IsLogNormAbsEventuallyPred σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def IsMatrixLinearEqZeroPred38 (U : MatrixLinearNs626 X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).matrix_linear_eventually_lem_2 (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).core_arithmetic_eq_lem_244 ((κ + Λ) ∘ A.proj j)

def ConvexMeasureNs48 (U : MatrixLinearNs626 X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : MatrixLinearNs626 (A.CoreArithmeticNs172 i) (k + 1)) (L : A.CoreArithmeticNs172 i → ℝ)
  (c : ℝ), V.IsMatrixLinearEqPred1430 → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.MatrixLinearNs1264 fun x => U.p (A.proj i x) l) → V.MatrixLinearNs48 L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 (L ∘ A.matrix_linear_eq_lem_192 h))) →
    ∃ᶠ l in polynomial_rings_exists_of_prime_lem k, (V.poly_eq_lem_2 l).degree_2 (ψ ∘ A.proj i) ≤ 2 * (V.poly_eq_lem_2 l).degree_2 L

end TowerConstants

def ArtinGaloisNs1702 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstants X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : MatrixLinearNs626 X n), U.AbelianHeightsNs8 (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  MatrixLinearNs54 (A.N j) (Quotient.mk'' : A.Z → A.CoreArithmeticNs172 j) univ ∧
  (∀ g : A.G, ∃ e : A.CoreArithmeticNs172 j ≃ₜ A.CoreArithmeticNs172 j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.matrix_linear_eq_lem_192 h = A.proj j ∧ IsCoveringMap (A.matrix_linear_eq_lem_192 h) ∧
    ∀ (n : ℕ) (V : MatrixLinearNs626 (A.CoreArithmeticNs172 i) n), V.AbelianHeightsNs8 (A.matrix_linear_eq_lem_192 h) ((A.N j).relIndex (A.N i))

def IsContExistsPred10 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → (∀ f, U.MatrixLinearNs1264 f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.MatrixLinearNs48 φ → ∃ a : ℤ, IsLogNormAbsEventuallyPred σ φ a) ∧
    ∀ φ, U.ConvexMeasureAlgebraNs φ → ∃ a, IsLogNormAbsEventuallyPred σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : MatrixLinearNs626 Y k) (ι : Y → X), V.IsMvpolyPolyAbsNeZeroPred2 → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.MatrixLinearNs1264 fun y => U.p (ι y) i) → (∀ σ, V.IsMvpolyPolyCoeffEqZeroPred2 σ → U.IsMvpolyPolyCoeffEqZeroPred2 (ι ∘ σ)) ∧
      (∀ f, U.MatrixLinearNs1264 f → V.MatrixLinearNs1264 (f ∘ ι)) ∧ (∀ B, U.MatrixLinearNs220 B → V.MatrixLinearNs220 (B ∘ ι)) ∧
      ∀ φ, U.ConvexMeasureAlgebraNs φ → V.ConvexMeasureAlgebraNs (φ ∘ ι)

def IsCoreArithmeticEqPred1630 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X) (ψ : X → ℝ),
  U.IsMvpolyPolyAbsNeZeroPred2 → U.ConvexMeasureAlgebraNs ψ → A.MatrixLinearStruct6 U ψ → A.ConvexMeasureNs48 U ψ

def IsCoreArithmeticEqPred1514 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X) (θ : X → ℝ),
  U.IsMvpolyPolyAbsNeZeroPred2 → U.ConvexMeasureAlgebraNs θ → A.IsCoreArithmeticIffPred86 U θ → U.ArtinGaloisNs68 θ → A.ContStruct12 U

end Arithmetic2.MilnorWood
