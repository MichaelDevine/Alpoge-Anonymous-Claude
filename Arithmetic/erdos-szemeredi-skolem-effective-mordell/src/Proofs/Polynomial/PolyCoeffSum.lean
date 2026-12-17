module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R]

def aux_decl_624 (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def aux_decl_499 (G u : R[X][Y]) : R[X][Y] :=
  derivative G * aux_decl_624 u - aux_decl_624 G * derivative u

def aux_decl_533 (G d a : R[X][Y]) : R[X][Y] :=
  d * aux_decl_499 G a - a * aux_decl_499 G d

abbrev auxDef_43 (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def aux_decl_762 {d : ℕ} (A : auxDef_43 d → R) : R[X][Y] :=
  ∑ q : auxDef_43 d, monomial q.1.2.val (monomial q.1.1.val (A q))

def polyCoeffDef_55 (d : ℕ) (u : R[X][Y]) (q : auxDef_43 d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def aux_decl_641 {n : ℕ} (A : auxDef_43 n → R) : R[X][Y] :=
  Y ^ n + aux_decl_762 fun q => if q.1.2.val < n then A q else 0

def AuxNs4957 {α : Type} [DecidableEq α] {d : ℕ} (L : α → auxDef_43 d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * polyCoeffDef_55 d (v b) q = if a = b then 1 else 0

def aux_decl_703 (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end aux_sym_5167.aux_sym_3096
