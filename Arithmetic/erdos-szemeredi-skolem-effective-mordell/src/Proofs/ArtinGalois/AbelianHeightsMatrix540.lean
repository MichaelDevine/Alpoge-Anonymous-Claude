module
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdeal
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs
public import Proofs.ArtinGalois.AbelianHeightsMatrixLinearLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def matrixDef_540 {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M)
    (z : Fin g → ℂ) : ℂ :=
  matrixDef_362 M τ z c / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM)

namespace AbelianVariety

variable {F : Type} [Field F]

def IsMatrixPropPred44 (A : AbelianVariety F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  SchemesCurvesStruct122 t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def matrixDef_676 (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.points_2 σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def SchemesCurvesConeNs (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.points_2 σ)
    (f : A.SchemesCurvesStruct8) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = sectionValue (Additive.toMul (ψ z)).left U s

end AbelianVariety

def MatrixDetStruct46 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    (∀ (f : A.SchemesCurvesStruct8) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V) ∧
    (∀ (f f' : A.SchemesCurvesStruct8) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V → A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.SchemesCurvesStruct8) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def IsMatrixLtPred26 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsMatrixPropPred44 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CoreArithmeticNs3768 A.dim M → L), i.comp (algebraMap K L) = σ →
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y → A.IsSchemesCurvesPropPred88 (4 * M ^ 2) j →
    ∀ c : CoreArithmeticNs3768 A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.SchemesCurvesStruct8),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, matrixDef_540 hM Ω c z = ∑ k, i (a k) * h k z

def IsMatrixLtPred40 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.points_2 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω →
      A.IsMatrixPropPred44 t u N Ω →
    ∀ (f : A.SchemesCurvesStruct8) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (CoreArithmeticNs3768 A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => matrixDef_362 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => matrixDef_362 M Ω z c) P / eval (fun c => matrixDef_362 M Ω z c) Q

def IsArtinGaloisEqPred528 : Prop :=
  IsDiffMatrixEqPred2 → IsMatrixPrimeEqPred2 → IsMatrixLtPred6 → MatrixDetStruct46 →
    IsMatrixLtPred26 → IsMatrixLtPred40 → ArtinGaloisStruct130 →
    IsMatrixLtPred50

def IsMatrixLtPred12 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel Ω → A.IsMatrixPropPred44 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : CoreArithmeticNs3768 A.dim M → L), i.comp (algebraMap K L) = σ →
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y → A.IsSchemesCurvesPropPred88 (4 * M ^ 2) j →
      IsMatrixPropPred16 L i Ω M

def IsArtinGaloisEqPred1016 : Prop :=
  IsDiffMatrixEqPred2 → IsMatrixLtPred24 → MatrixDetStruct46 → IsMatrixLtPred26 →
    ArtinGaloisStruct130 → IsMatrixLtPred12

end Arithmetic2.AbelianHeights
