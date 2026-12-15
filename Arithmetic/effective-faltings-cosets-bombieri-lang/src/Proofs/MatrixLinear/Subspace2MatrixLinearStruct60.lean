module
public import Proofs.MatrixLinear.Subspace2MatrixLinearNs966

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open MvPolynomial

abbrev MatrixLinearStruct60 (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev MatrixLinearNs1618 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ MatrixLinearStruct60 N q r₁ ⊕
    (MatrixLinearStruct60 N q r₁ × Fin N × Fin (N - 1)) ⊕ MatrixLinearStruct60 N q r₁ ⊕ Fin 8

namespace MatrixLinearNs1618
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : MatrixLinearNs1618 N q d r₁ := .inl (b, i)
abbrev tensor_liouville_eq_lem (ρ : Fin d) : MatrixLinearNs1618 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : MatrixLinearNs1618 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : MatrixLinearNs1618 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : MatrixLinearStruct60 N q r₁) : MatrixLinearNs1618 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : MatrixLinearStruct60 N q r₁) (i : Fin N) (b : Fin (N - 1)) : MatrixLinearNs1618 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : MatrixLinearStruct60 N q r₁) : MatrixLinearNs1618 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev mvpoly_poly_eq_lem (k : Fin 8) : MatrixLinearNs1618 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev mvpolyPolyDef_720 : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 0
abbrev IsSuppAbsLePred : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 1
abbrev val_exists_lem : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 2
abbrev a : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 3
abbrev mvpoly_poly_eq_lem_10 : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 4
abbrev g : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 5
abbrev coreArithmeticDef_32 : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 6
abbrev absDef_12 : MatrixLinearNs1618 N q d r₁ := mvpoly_poly_eq_lem 7
end MatrixLinearNs1618

abbrev MvpolyPolyMatrixStruct60 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (MatrixLinearStruct60 N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def mvpolyPolyMatrixDef_118 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (MatrixLinearNs1618 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (MatrixLinearNs1618.y b j)

def mvpolyPolyMatrixDef_48 (j : Fin N) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (MatrixLinearNs1618.y b (IsMatrixLinearLtPred40 j i)) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R))

def mvpolyPolyMatrixDef_30 (G : MatrixLinearStruct60 N q r₁ → ℕ) (g : MatrixLinearStruct60 N q r₁) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (MatrixLinearNs1618.u g') ^ G g'

def mvpolyPolyAbsDef_54 (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : MatrixLinearStruct60 N q r₁ → ℕ) (PolynomialRingsNs1066 : ℕ) : MvpolyPolyMatrixStruct60 N q d r₁ → MvPolynomial (MatrixLinearNs1618 N q d r₁) R
  | .inl (ρ, i, b) => X (MatrixLinearNs1618.n ρ i b) - X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) * mvpolyPolyMatrixDef_118 R B (val_fld_3768 ρ) i b
  | .inr (.inl ρ) => X (MatrixLinearNs1618.n' ρ) - X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) * X MatrixLinearNs1618.mvpolyPolyDef_720
  | .inr (.inr (.inl k)) =>
    ![X MatrixLinearNs1618.IsSuppAbsLePred - (∑ ρ : Fin d, X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ)) ^ e * X MatrixLinearNs1618.mvpolyPolyDef_720,
      X MatrixLinearNs1618.val_exists_lem - X MatrixLinearNs1618.IsSuppAbsLePred * ∏ g : MatrixLinearStruct60 N q r₁, X (MatrixLinearNs1618.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * mvpolyPolyMatrixDef_118 R B g.1 i b - X (MatrixLinearNs1618.u g) ^ (g.2 i : ℕ) * X (MatrixLinearNs1618.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : MatrixLinearStruct60 N q r₁, X (MatrixLinearNs1618.A g) * mvpolyPolyMatrixDef_30 R G g) - C (M : R) ^ PolynomialRingsNs1066,
      C (M₀ : R) * mvpolyPolyMatrixDef_48 R j₁ - X MatrixLinearNs1618.g * X MatrixLinearNs1618.a,
      C (M₀ : R) * (mvpolyPolyMatrixDef_48 R j₂ + C (combinatoricsGraphDef_306 : R) * mvpolyPolyMatrixDef_48 R j₁) - X MatrixLinearNs1618.g * X MatrixLinearNs1618.mvpoly_poly_eq_lem_10,
      X MatrixLinearNs1618.coreArithmeticDef_32 * X MatrixLinearNs1618.a + X MatrixLinearNs1618.absDef_12 * X MatrixLinearNs1618.mvpoly_poly_eq_lem_10 - C (M₀ : R)] k
end

def absDef_166 {N q d r₁ : ℕ} : ℕ → MatrixLinearNs1618 N q d r₁
  | 0 => MatrixLinearNs1618.val_exists_lem
  | _ + 1 => MatrixLinearNs1618.mvpoly_poly_eq_lem_10

end Arithmetic2.Roth.Subspace2
