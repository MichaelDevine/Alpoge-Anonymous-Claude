module
public import Proofs.CoreArithmetic.CorollariesMatrixZmodMatrixPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

noncomputable def matrixZmodDef_8 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * f Y

def CoreArithmeticNs320 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (A : ℕ)
    (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  ∀ X, PolynomialRingsNs2194 p A (F X) (fun k => c ((k : ℤ) - A) X) ∧
    (∀ m : ℤ, m < -(A : ℤ) → c m X = 0) ∧ ∀ m : ℤ, (m : ZMod p) ≠ -X.det → c m X = 0

def MatrixLinearNs2452 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  (∃ A c, CoreArithmeticNs320 F A c) ∧
    ∀ X τ, F X (ModularGroup.S • τ) = matrixZmodDef_8 (fun Y => F Y τ) X

def CoreArithmeticNs3774 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  MatrixLinearNs2452 F ∧ ∃ (A d : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 < d ∧
    CoreArithmeticNs320 F A c ∧ ∀ m X, ∃ z : ℤ, c m X = z / d

def MatrixLinearNs930 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) : Prop :=
  ∃ A c, CoreArithmeticNs320 F A c ∧ ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ)

variable (p) in
noncomputable def IsSubmoduleMatrixAbsExistsPred4 : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ {P | ∃ F, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P}

variable (p) in
noncomputable def IsSubmoduleMatrixDetExistsPred : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ
    ({P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∧ P = Finsupp.single (m, X) 1} ∪
      {P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), P = Finsupp.single (m, X) 1 - Finsupp.single (m, -X) 1})

variable (p) in
abbrev MatrixZmodStruct8 : Type :=
  (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) ⧸ (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p)

def CoreArithmeticNs1922 (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  (∀ X, PolynomialRingsNs2194 p 0 (G X) (fun m => g m X)) ∧
    (∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) ∧
    ∀ X τ, G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) * G Y τ)

def IsMvpolyPolySuppEqZeroPred (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (h_mem_hyp_434 h_eq_zero_hyp_44 : ℕ → ℝ) : Prop :=
  ∀ G g, CoreArithmeticNs1922 G g → HasSum (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
    (wittSubspaceDef_850 h_mem_hyp_434 h_eq_zero_hyp_44 ψ mvpolyPolyProdDef_8.2 mvpolyPolyProdDef_8.1 : ℂ) * g mvpolyPolyProdDef_8.1 mvpolyPolyProdDef_8.2) 0

noncomputable def matrixDef_28 (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (lam (Finsupp.single (m, X) 1) : ℂ)

def matrixZmodDef (A : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (n : ℤ) : ℂ :=
  ∑ X, ∑ m ∈ Finset.range ((n * p + A).toNat + 1), c (n * p - m) X * g m X

noncomputable def matrixZmodDef_2 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    φ !![Y 0 0, v 0; Y 1 0, v 1] * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

noncomputable def mvpolyPolyDef_900
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    ZMod.stdAddChar (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det) *
      MvPolynomial.aeval (fun core_arithmetic_iff_lem_206 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
        absZmodDef_24 core_arithmetic_iff_lem_206.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec core_arithmetic_iff_lem_206.2.1) τ) f
  else 0

noncomputable def mvpolyPolyDef_270
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  matrixZmodDef_2 (fun Y => mvpolyPolyDef_900 f Y₀ k Y τ) X

noncomputable def derivPolyDef (P : Polynomial ℂ) (τ : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * deriv (fun z : ℂ => P.eval (discrMatrixDef (ofComplex z))) (τ : ℂ)

end Corollaries
