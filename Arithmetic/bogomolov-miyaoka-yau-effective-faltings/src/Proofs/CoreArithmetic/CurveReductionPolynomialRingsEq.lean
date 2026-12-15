module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R]

def polynomial_rings_eq_lem_2266 (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def polynomial_rings_eq_lem_660 (G u : R[X][Y]) : R[X][Y] :=
  derivative G * polynomial_rings_eq_lem_2266 u - polynomial_rings_eq_lem_2266 G * derivative u

def polynomial_rings_eq_lem_1032 (G d a : R[X][Y]) : R[X][Y] :=
  d * polynomial_rings_eq_lem_660 G a - a * polynomial_rings_eq_lem_660 G d

abbrev CoreArithmeticStruct2 (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def polynomial_rings_eq_lem_4146 {d : ℕ} (A : CoreArithmeticStruct2 d → R) : R[X][Y] :=
  ∑ q : CoreArithmeticStruct2 d, monomial q.1.2.val (monomial q.1.1.val (A q))

def coeffDef_94 (d : ℕ) (u : R[X][Y]) (q : CoreArithmeticStruct2 d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def polynomial_rings_eq_lem_2550 {n : ℕ} (A : CoreArithmeticStruct2 n → R) : R[X][Y] :=
  Y ^ n + polynomial_rings_eq_lem_4146 fun q => if q.1.2.val < n then A q else 0

def CoreArithmeticNs2890 {α : Type} [DecidableEq α] {d : ℕ} (L : α → CoreArithmeticStruct2 d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * coeffDef_94 d (v b) q = if a = b then 1 else 0

def polynomial_rings_prop_lem_984 (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end Arithmetic2.CurveReduction
