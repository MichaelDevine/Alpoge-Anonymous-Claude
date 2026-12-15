import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearNs966

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def mvpolyPolyProdDef_20 (G : ℕ) (f : Fin q) : MvPolynomial (MatrixLinearNs966 N q d) R := ∏ i : Fin N, X (MatrixLinearNs966.u f i) ^ G

def mvpolyPolyMatrixDef_38 (G : ℕ) (f : Fin q) : MvPolynomial (MatrixLinearNs966 N q d) R := ∏ f' ∈ Finset.univ.erase f, mvpolyPolyProdDef_20 R G f'

def mvpolyPolyAbsDef_72 (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ)
    (j₁ j₂ : Fin N)
    (e G PolynomialRingsNs1066 r : ℕ) : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R
  | .inl (ρ, i, b) => X (MatrixLinearNs966.n ρ i b) - X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) * monoDef_8 R B (val_fld_3768 ρ) i b
  | .inr (.inl ρ) => X (MatrixLinearNs966.n' ρ) - X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) * X MatrixLinearNs966.mvpolyPolyDef_720
  | .inr (.inr (.inl k)) =>
    ![X MatrixLinearNs966.IsSuppAbsLePred - (∑ ρ : Fin d, X (MatrixLinearNs966.tensor_liouville_eq_lem ρ)) ^ e * X MatrixLinearNs966.mvpolyPolyDef_720,
      X MatrixLinearNs966.val_exists_lem - X MatrixLinearNs966.IsSuppAbsLePred * ∏ f : Fin q, mvpolyPolyProdDef_20 R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * monoDef_8 R B f i b - X (MatrixLinearNs966.u f i) ^ r * X
      (MatrixLinearNs966.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (MatrixLinearNs966.A f) * mvpolyPolyMatrixDef_38 R G f) - C (M : R) ^ PolynomialRingsNs1066,
      C (M₀ : R) * mvpolyPolyMatrixDef_156 R j₁ - X MatrixLinearNs966.g * X MatrixLinearNs966.a,
      C (M₀ : R) * (mvpolyPolyMatrixDef_156 R j₂ + C (combinatoricsGraphDef_306 : R) * mvpolyPolyMatrixDef_156 R j₁) - X MatrixLinearNs966.g * X MatrixLinearNs966.mvpoly_poly_eq_lem_10,
      X MatrixLinearNs966.coreArithmeticDef_32 * X MatrixLinearNs966.a + X MatrixLinearNs966.absDef_12 * X MatrixLinearNs966.mvpoly_poly_eq_lem_10 - C (M₀ : R)] k

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
