import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ComplexAnalyticNs160 {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure AnalyticConvexStruct {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  val_fld_3956 : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, IsMvpolyPolyEventuallyPred6 u a
def IsSubmoduleMatrixMemPred {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : MatrixLinearNs1134 g m} {v1 : complexAnalyticDef_90 g}
def ComplexAnalyticNs122.G (C : ComplexAnalyticNs122 U v1) (v : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℂ := (C.μ v)⁻¹ • C.IsPrimeAbsMemPred v
structure CoreArithmeticNs228 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic_fld_2 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  sum_eq_of_diff_lem : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : ComplexAnalyticNs160 (ball 0 ρ) a
  ne : Nonempty d1
  prop_fld_2358 : ∀ p, ComplexAnalyticNs22 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  abs_eq_lem_1334 : ∀ j, ComplexAnalyticNs22 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  prop_fld_2276 : ∀ i j, ComplexAnalyticNs22 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure ComplexAnalyticNs2 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : ComplexAnalyticNs60 (d1 ⊕ d2) (m ⊕ PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)
  σ : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  artinGaloisDef_1108 : (d1 ⊕ d2 → ℂ) → AbelianHeightsNs14 g ℂ
  abs_ne_zero_of_mvpoly_poly_lem_22 : AnalyticConvexStruct a Δ D
  sub : Δ ⊆ ball 0 ρ
  polynomial_rings_eq_lem_5700 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analytic_fld_4 : AnalyticOnNhd ℂ σ D
  analytic_fld : AnalyticOnNhd ℂ ξ D
  convexMeasureDef_704 : IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 D
  prop_fld_968 : ∀ p, IsMatrixLinearEqPred582 D fun w => σ w p
  mvpoly_poly_exists_lem_76 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, zmodDef_250 (Q.P j) w (Sum.elim (ξ w) (fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => artinGaloisDef_1108 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ artinGaloisDef_1108 (a u) = C.G (α u)
structure ComplexAnalyticNs64 (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends ComplexAnalyticNs2 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 g
  card_ne_zero_of_mvpoly_poly_lem : AnalyticOnNhd ℂ s D
  matrix_linear_eventually_lem_18 : ∀ w ∈ D, s w ∈ C.W ∧ (artinGaloisDef_1108 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  val_prod_le_lem : ∀ u ∈ Δ, s (a u) = α u
def ComplexAnalyticNs64.c {C : ComplexAnalyticNs122 U v1} {α : ℂ → complexAnalyticDef_90 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : ComplexAnalyticNs64 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : AbelianHeightsNs14 g ℂ := X.artinGaloisDef_1108 w * (C.G (X.s w))⁻¹
end

def MatrixLinearNs996 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, ComplexAnalyticNs22 D a fun w => φ w k) →
    ComplexAnalyticNs22 D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, ComplexAnalyticNs22 D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, ComplexAnalyticNs22 D a φ → ComplexAnalyticNs22 D a ψ → ComplexAnalyticNs22 D a (fun w => φ w + ψ w) ∧ ComplexAnalyticNs22 D a (fun w => φ w * ψ w)) ∧
  (∀ φ, ComplexAnalyticNs22 D a φ → (∀ w ∈ D, φ w ≠ 0) → ComplexAnalyticNs22 D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → ComplexAnalyticNs22 D a (fun w => MvPolynomial.eval (a w) h * φ w) → ComplexAnalyticNs22 D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, ComplexAnalyticNs22 D a fun w => ξ w k) →
    ComplexAnalyticNs22 D a φ → ComplexAnalyticNs22 D a fun w => zmodDef_250 R (ξ w) (φ w)
def WittSubspaceWeightNs10 : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → IsMatrixLinearEqPred582 D δ → IsMvpolyPolyEventuallyPred6 u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → ComplexAnalyticNs160 Δ a → ∀ u ∈ Δ, IsMvpolyPolyEventuallyPred6 u a
def MvpolyPolyAnalyticStruct : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    ComplexAnalyticNs22 W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, zmodDef_250 R (x v) (φ v) = 0
def IsComplexAnalyticEqPred24 : Prop := DerivInjStruct → MvpolyPolyAnalyticStruct
def MvpolyPolyAnalyticStruct2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ ComplexAnalyticNs22 D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, zmodDef_250 R (ξ w) (φ w) = 0) → ComplexAnalyticNs22 D a φ
def IsComplexAnalyticEqPred272 : Prop := MatrixLinearNs996 → MvpolyPolyAnalyticStruct2
def ComplexAnalyticStruct24 : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, ComplexAnalyticNs160 D (fun w (i : s) => f w i.1) ∧
    ∀ j, ComplexAnalyticNs22 D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), ComplexAnalyticNs160 D a → ∃ s : Finset ι,
    ComplexAnalyticNs160 D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, ComplexAnalyticNs22 D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def MvpolyPolyStruct14 : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : ComplexAnalyticNs60 d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def ArtinGaloisNs2224 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → IsMatrixLinearEqPred582 D φ → IsMatrixLinearEqPred582 D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → ComplexAnalyticNs22 D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def IsComplexAnalyticEqPred170 : Prop := MatrixLinearNs996 → MvpolyPolyStruct14 → ArtinGaloisNs2224
def MatrixLinearNs1506 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (α : ℂ → complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (complexAnalyticDef_106 g ⊕ complexAnalyticDef_106 g)) (t : Finset (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), CoreArithmeticNs228 C α ρ a ∧
      IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def IsComplexAnalyticEqPred294 : Prop := WittSubspaceWeightNs10 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ComplexAnalyticStruct24 → MatrixLinearNs1506
def IsComplexAnalyticEqPred148 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → Nonempty (ComplexAnalyticNs2 C α ρ a)
def IsComplexAnalyticEqPred258 : Prop := CoreArithmeticNs100 → WittSubspaceWeightNs10 → MvpolyPolyStruct14 → IsComplexAnalyticEqPred148
def IsComplexAnalyticEqPred184 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → ComplexAnalyticNs2 C α ρ a → Nonempty (ComplexAnalyticNs64 C α ρ a)
def IsComplexAnalyticEqPred280 : Prop := PolynomialRingsNs994 → DerivInjStruct → IsComplexAnalyticEqPred184
def IsDerivEqZeroPred2 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), CoreArithmeticNs228 C α ρ a → ∀ X : ComplexAnalyticNs64 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.artinGaloisDef_1108 w).toBlocks₁₂ = sym (X.σ w) * (X.artinGaloisDef_1108 w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def IsComplexAnalyticEqPred100 : Prop := MatrixLinearNs996 → WittSubspaceWeightNs10 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ArtinGaloisNs2224 → IsDerivEqZeroPred2
def MatrixLinearNs2746 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : ComplexAnalyticNs64 C α ρ a),
    IsAnalyticMatrixMatrixEqPred ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, IsMatrixLinearEqPred582 X.D fun w => artinGaloisDef_26 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      artinGaloisDef_26 X.c i w = convexMeasureDef_96 ℂ X.artinGaloisDef_1108 w (Pi.single i 1) * (X.artinGaloisDef_1108 w)⁻¹
def IsComplexAnalyticEqPred18 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → MatrixLinearNs996 → MvpolyPolyAnalyticStruct → MvpolyPolyAnalyticStruct2 → ArtinGaloisNs2224 → MatrixLinearNs2746
end MatrixLinearNs2372.MatrixLinearNs1428
