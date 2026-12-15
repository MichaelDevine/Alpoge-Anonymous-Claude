module
public import Proofs.ArtinGalois.AbelianHeightsMatrix540

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry MvPolynomial

def MatrixDetStruct26 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens), Nonempty W → ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ z ∈ V₀, ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M z)).left ⁻¹ᵁ W

def MatrixDetStruct8 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (f : A.SchemesCurvesStruct8) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V

def IsSchemesCurvesEqPred372 : Prop := MatrixDetStruct26 → MatrixDetStruct8

def MatrixDetStruct6 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (f f' : A.SchemesCurvesStruct8) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V → A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f' h V →
      f = f'

def IsSchemesCurvesEqPred16 : Prop := MatrixDetStruct26 → MatrixDetStruct6

def MatrixDetStruct16 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.SchemesCurvesStruct8) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def MatrixDetStruct42 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.SchemesCurvesStruct8) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty → LinearIndependent F f →
      (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, c k = 0

def IsSchemesCurvesEqPred136 : Prop :=
  MatrixDetStruct42 → MatrixDetStruct16

def IsMvpolyPolyDiffExistsPred2 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)) * H z =
        G z * H (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ))) →
    ∃ (P Q : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) (e : ℕ), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
      (∃ z, eval (fun c => matrixDef_362 M Ω z c) Q ≠ 0) ∧
      ∀ z, G z * eval (fun c => matrixDef_362 M Ω z c) Q = H z * eval (fun c => matrixDef_362 M Ω z c) P

def MatrixDetStruct12 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ (f : A.SchemesCurvesStruct8) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (G H h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧
        Differentiable ℂ G ∧ Differentiable ℂ H ∧ IsOpen V ∧ V.Nonempty ∧
        A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V ∧ (∀ z ∈ V, H z ≠ 0 ∧ h z = G z / H z) ∧
        ∀ v, u (N.mulVec v) = 0 → ∀ z, G (z + (M : ℂ) • v) * H z = G z * H (z + (M : ℂ) • v)

def MatrixDetStruct38 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ f : A.SchemesCurvesStruct8, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W))
      (G H : (Fin A.dim → ℂ) → ℂ),
      (A.toOver.left.germToFunctionField W).hom s = f ∧ Differentiable ℂ G ∧ Differentiable ℂ H ∧
      (∃ z, H z ≠ 0) ∧
      ∀ z, ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M z)).left ⁻¹ᵁ W →
        H z * AbelianVariety.sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W s = G z

def IsSchemesCurvesEqPred108 : Prop :=
  MatrixDetStruct26 → MatrixDetStruct38 → MatrixDetStruct12

def IsSchemesCurvesEqPred324 : Prop :=
  IsDiffMatrixEqPred2 → IsMvpolyPolyDiffExistsPred2 → MatrixDetStruct12 →
    IsMatrixLtPred40

end Arithmetic2.AbelianHeights
