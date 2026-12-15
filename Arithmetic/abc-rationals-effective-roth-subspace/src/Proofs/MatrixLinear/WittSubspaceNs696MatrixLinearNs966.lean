import Proofs.WittSubspace.Subspace2MatrixMatrix218Part2
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open MvPolynomial

abbrev MatrixLinearNs966 (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace MatrixLinearNs966
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : MatrixLinearNs966 N q d := .inl (b, i)
abbrev tensor_liouville_eq_lem (ρ : Fin d) : MatrixLinearNs966 N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : MatrixLinearNs966 N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : MatrixLinearNs966 N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : MatrixLinearNs966 N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : MatrixLinearNs966 N q d := .inr (.inr (.inr (.inr (.inr
    (.inl (f, i, b))))))
abbrev A (f : Fin q) : MatrixLinearNs966 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev mvpoly_poly_eq_lem (k : Fin 8) : MatrixLinearNs966 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev mvpolyPolyDef_720 : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 0
abbrev IsSuppAbsLePred : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 1
abbrev val_exists_lem : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 2
abbrev a : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 3
abbrev mvpoly_poly_eq_lem_10 : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 4
abbrev g : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 5
abbrev coreArithmeticDef_32 : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 6
abbrev absDef_12 : MatrixLinearNs966 N q d := mvpoly_poly_eq_lem 7
end MatrixLinearNs966

abbrev MatrixLinearStruct120 (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def IsMatrixLinearLtPred40 {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def monoDef_8 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (MatrixLinearNs966 N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (MatrixLinearNs966.y b j)

def mvpolyPolyMatrixDef_156 (j : Fin N) : MvPolynomial (MatrixLinearNs966 N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (MatrixLinearNs966.y b (IsMatrixLinearLtPred40 j i)) :
      MvPolynomial (MatrixLinearNs966 N q d) R))

def mvpolyPolyMatrixDef_106 (f : Fin q) : MvPolynomial (MatrixLinearNs966 N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (MatrixLinearNs966.u f' i)

def mvpolyPolyAbsDef_6 (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ :
    Fin N)
    (e G r : ℕ) : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R
  | .inl (ρ, i, b) => X (MatrixLinearNs966.n ρ i b) - X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) * monoDef_8 R B (val_fld_3768 ρ) i b
  | .inr (.inl ρ) => X (MatrixLinearNs966.n' ρ) - X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) * X MatrixLinearNs966.mvpolyPolyDef_720
  | .inr (.inr (.inl k)) =>
    ![X MatrixLinearNs966.IsSuppAbsLePred - (∑ ρ : Fin d, X (MatrixLinearNs966.tensor_liouville_eq_lem ρ)) ^ e * X MatrixLinearNs966.mvpolyPolyDef_720,
      X MatrixLinearNs966.val_exists_lem - X MatrixLinearNs966.IsSuppAbsLePred * ∏ f : Fin q, ∏ i : Fin N, X (MatrixLinearNs966.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * monoDef_8 R B f i b - X (MatrixLinearNs966.u f
      i) ^ r * X (MatrixLinearNs966.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (MatrixLinearNs966.A f) * mvpolyPolyMatrixDef_106 R f) - C (M : R),
      C (M₀ : R) * mvpolyPolyMatrixDef_156 R j₁ - X MatrixLinearNs966.g * X MatrixLinearNs966.a,
      C (M₀ : R) * (mvpolyPolyMatrixDef_156 R j₂ + C (combinatoricsGraphDef_306 : R) * mvpolyPolyMatrixDef_156 R j₁) - X MatrixLinearNs966.g * X MatrixLinearNs966.mvpoly_poly_eq_lem_10,
      X MatrixLinearNs966.coreArithmeticDef_32 * X MatrixLinearNs966.a + X MatrixLinearNs966.absDef_12 * X MatrixLinearNs966.mvpoly_poly_eq_lem_10 - C (M₀ : R)] k
end

def absDef_234 {N q d : ℕ} : ℕ → MatrixLinearNs966 N q d
  | 0 => MatrixLinearNs966.val_exists_lem
  | _ + 1 => MatrixLinearNs966.mvpoly_poly_eq_lem_10

end ExplicitBounds.WittSubspaceNs696
