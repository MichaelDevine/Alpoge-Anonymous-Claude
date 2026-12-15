import Mathlib

namespace PolynomialRingsNs
open MvPolynomial
noncomputable section

abbrev ArtinGaloisStruct462 : Type := AlgebraicClosure ℚ

structure PolynomialRingsNs582 (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462
  homogeneous : ∀ i, (F i).IsHomogeneous d
  prop_fld_1726 : ∀ y : Fin (N + 1) → ArtinGaloisStruct462, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def PolynomialRingsNs582.zmodZmodDef_10 (f : PolynomialRingsNs582 N d) (x : Fin (N + 1) → ArtinGaloisStruct462) (n : ℕ) : Fin (N + 1) → ArtinGaloisStruct462 :=
  (fun y i => eval y (f.F i))^[n] x

def PolynomialRingsNs582.matrix_linear_eq_lem_128 (f : PolynomialRingsNs582 N d) : MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462 := (Matrix.of fun i j => pderiv j (f.F i)).det

def PolynomialRingsNs582.IsMvpolyPolyAbsEqZeroPred8 (f : PolynomialRingsNs582 N d) (x : Fin (N + 1) → ArtinGaloisStruct462) (W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.zmodZmodDef_10 x n) A = 0}

def IsMvpolyPolyMvpolyExistsPred10 (W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def MvpolyPolyStruct90 (W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y)) ≤ 1

def IsAbsExistsPred122 (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def Plane : Prop := ∀ (d : ℕ) (f : PolynomialRingsNs582 2 d), 2 ≤ d → ∀ x : Fin 3 → ArtinGaloisStruct462, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) ArtinGaloisStruct462), IsMvpolyPolyMvpolyExistsPred10 W → IsAbsExistsPred122 (f.IsMvpolyPolyAbsEqZeroPred8 x W)

def Curves : Prop := ∀ (N d : ℕ) (f : PolynomialRingsNs582 N d), 2 ≤ d → ∀ x : Fin (N + 1) → ArtinGaloisStruct462, x ≠ 0 →
  (f.IsMvpolyPolyAbsEqZeroPred8 x {f.matrix_linear_eq_lem_128}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462), IsMvpolyPolyMvpolyExistsPred10 W → MvpolyPolyStruct90 W →
    IsAbsExistsPred122 (f.IsMvpolyPolyAbsEqZeroPred8 x W)

end
end PolynomialRingsNs
