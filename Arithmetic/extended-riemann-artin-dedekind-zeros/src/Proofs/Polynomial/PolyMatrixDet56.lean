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

namespace aux_sym_10207.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def aux_decl_274 (v : Fin 3) : ℝ := 1 - A v

def aux_sym_9676 : ℝ := (∑ v, aux_decl_274 v * Real.log (aux_decl_274 v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def aux_sym_235 (x : ℝ) : ℝ := max 0 (x - ∑ v, |aux_decl_274 v - (ev x v : ℝ) * x|) / 2

def aux_sym_7106 (r : ℕ) : ℕ := (r + 2).choose 3

def aux_sym_115 : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def auxDef_2872 : ℝ := 14 / 25

def aux_sym_4933 : ℝ := 6 / 25

def aux_sym_3650 : ℝ := 4 / 25

def aux_sym_5171 (σ τ : ℝ) : ℝ := auxDef_2872 + aux_sym_4933 * (σ + τ) + aux_sym_3650 * σ * τ

def det : ℝ := auxDef_2872 * aux_sym_3650 - aux_sym_4933 ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (aux_decl_274 v * A v)

def aux_decl_227 (v : Fin 3) : ℝ[X] :=
  match aux_sym_115 v with
  | some t => Polynomial.C ((auxDef_2872 + aux_sym_4933 * t) / la v) + Polynomial.C ((aux_sym_4933 + aux_sym_3650 * t) / la v) * X
  | none => Polynomial.C (aux_sym_4933 / la v) + Polynomial.C (aux_sym_3650 / la v) * X

def aux_decl_28 (v : Fin 3) : ℝ[X] :=
  match aux_sym_115 v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def polyDef_38 : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C auxDef_2872 + Polynomial.C aux_sym_4933 * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C aux_sym_4933 + Polynomial.C aux_sym_3650 * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def auxDef_4613 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((polyDef_38 ^ r).coeff j).coeff i

def aux_sym_998 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * aux_decl_227 v ^ (r - (l : ℕ)) *
    aux_decl_28 v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def aux_sym_6353 (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((auxDef_4613 r)⁻¹ *ᵥ y)

def matrixDef_35 {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def matrixDef_64 {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match aux_sym_115 v with
  | some t => matrixDef_35 r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def aux_decl_460 {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  matrixDef_64 r v *ᵥ Z

def aux_sym_10369 {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end aux_sym_10207.Filter
