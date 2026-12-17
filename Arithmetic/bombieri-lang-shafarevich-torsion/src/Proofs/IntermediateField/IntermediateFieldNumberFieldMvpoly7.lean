module
public import Proofs.Galois.GaloisIntermediateFieldNumberField4
public import Proofs.Measure.MeasureIntermediateFieldNumberField3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly49

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def matrixComplexDef_113 {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M)
    (z : Fin g → ℂ) : ℂ :=
  aux_sym_3667 M τ z c / aux_sym_3667 M τ z (aux_sym_5276 hM)

namespace AuxNs6036

variable {F : Type} [Field F]

def matrixDetRingHomDef_19 (A : AuxNs6036 F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  complex_deriv_aux t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def aux_sym_7692 (A : AuxNs6036 F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.aux_decl_252 σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def AuxNs5367 (A : AuxNs6036 F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.aux_decl_252 σ)
    (f : A.auxDef_212) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = aux_sym_3936 (Additive.toMul (ψ z)).left U s

end AuxNs6036

def matrixDetLinIndepDef_10 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AuxNs6036.complex_deriv_aux t u →
    N.det ≠ 0 →
    (∀ (f : A.auxDef_212) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.AuxNs5367 (A.aux_sym_7692 u N M) f h V) ∧
    (∀ (f f' : A.auxDef_212) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.AuxNs5367 (A.aux_sym_7692 u N M) f h V → A.AuxNs5367 (A.aux_sym_7692 u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.auxDef_212) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def intermediateFieldNumberFieldMatrixDef_7 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), AuxNs1421 Ω → A.matrixDetRingHomDef_19 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : aux_sym_10374 A.dim M → L), i.comp (algebraMap K L) = σ →
      ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y → A.algHomDef_216 (4 * M ^ 2) j →
    ∀ c : aux_sym_10374 A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.auxDef_212),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, matrixComplexDef_113 hM Ω c z = ∑ k, i (a k) * h k z

def intermediateFieldNumberFieldMvpolyDef_17 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), AuxNs1421 Ω →
      A.matrixDetRingHomDef_19 t u N Ω →
    ∀ (f : A.auxDef_212) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (aux_sym_10374 A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.AuxNs5367 (A.aux_sym_7692 u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => aux_sym_3667 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => aux_sym_3667 M Ω z c) P / eval (fun c => aux_sym_3667 M Ω z c) Q

def auxDef_3264 : Prop :=
  matrixComplexDerivDef_22 → matrixRingHomComplexDef_3 → matrixRingHomComplexDef_4 → matrixDetLinIndepDef_10 →
    intermediateFieldNumberFieldMatrixDef_7 → intermediateFieldNumberFieldMvpolyDef_17 → algHomDef_47 →
    intermediateFieldNumberFieldMvpolyDef_23

def intermediateFieldNumberFieldMatrixDef_5 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), AuxNs1421 Ω → A.matrixDetRingHomDef_19 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : aux_sym_10374 A.dim M → L), i.comp (algebraMap K L) = σ →
      ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y → A.algHomDef_216 (4 * M ^ 2) j →
      mvpolyMatrixIdealDef_3 L i Ω M

def auxDef_6417 : Prop :=
  matrixComplexDerivDef_22 → matrixRingHomComplexDef_11 → matrixDetLinIndepDef_10 → intermediateFieldNumberFieldMatrixDef_7 →
    algHomDef_47 → intermediateFieldNumberFieldMatrixDef_5

end aux_sym_5167.aux_sym_6953
