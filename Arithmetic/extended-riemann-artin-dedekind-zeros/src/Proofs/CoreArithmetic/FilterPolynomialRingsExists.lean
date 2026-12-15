module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def polynomial_rings_exists_lem_10 (v : Fin 3) : ℝ := 1 - A v

def artinGaloisDef_1432 : ℝ := (∑ v, polynomial_rings_exists_lem_10 v * Real.log (polynomial_rings_exists_lem_10 v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def PolynomialRingsNs64 (x : ℝ) : ℝ := max 0 (x - ∑ v, |polynomial_rings_exists_lem_10 v - (ev x v : ℝ) * x|) / 2

def ArtinGaloisNs2082 (r : ℕ) : ℕ := (r + 2).choose 3

def polynomial_rings_dvd_of_mvpoly_poly_lem : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def coreArithmeticDef_632 : ℝ := 14 / 25

def coreArithmeticDef_1294 : ℝ := 6 / 25

def coreArithmeticDef_976 : ℝ := 4 / 25

def ArtinGaloisNs1484 (σ τ : ℝ) : ℝ := coreArithmeticDef_632 + coreArithmeticDef_1294 * (σ + τ) + coreArithmeticDef_976 * σ * τ

def det : ℝ := coreArithmeticDef_632 * coreArithmeticDef_976 - coreArithmeticDef_1294 ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (polynomial_rings_exists_lem_10 v * A v)

def submoduleDef_8 (v : Fin 3) : ℝ[X] :=
  match polynomial_rings_dvd_of_mvpoly_poly_lem v with
  | some t => Polynomial.C ((coreArithmeticDef_632 + coreArithmeticDef_1294 * t) / la v) + Polynomial.C ((coreArithmeticDef_1294 + coreArithmeticDef_976 * t) / la v) * X
  | none => Polynomial.C (coreArithmeticDef_1294 / la v) + Polynomial.C (coreArithmeticDef_976 / la v) * X

def core_arithmetic_eq_lem_18 (v : Fin 3) : ℝ[X] :=
  match polynomial_rings_dvd_of_mvpoly_poly_lem v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def polyMatrixDef_2 : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C coreArithmeticDef_632 + Polynomial.C coreArithmeticDef_1294 * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C coreArithmeticDef_1294 + Polynomial.C coreArithmeticDef_976 * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def absDef_208 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((polyMatrixDef_2 ^ r).coeff j).coeff i

def MatrixLinearNs298 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * submoduleDef_8 v ^ (r - (l : ℕ)) *
    core_arithmetic_eq_lem_18 v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def CoreArithmeticNs2378 (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((absDef_208 r)⁻¹ *ᵥ y)

def matrixDef_98 {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def matrixAbsDef_2 {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match polynomial_rings_dvd_of_mvpoly_poly_lem v with
  | some t => matrixDef_98 r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def wittSubspaceDef_30 {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  matrixAbsDef_2 r v *ᵥ Z

def zmodDef_386 {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end ArtinDedekindLSeries.Filter
