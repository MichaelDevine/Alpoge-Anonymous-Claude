module
public import Mathlib

@[expose] public section

open Polynomial

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def mvpolyPolySuppDef_52 (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def suppCoeffAbsDef {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def absDef_42 : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (absDef_42 S ((N + 1) * N))

def IsMatrixLinearLePred68 (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def mvpolyPolyDef_106 (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def IsMatrixMatrixLePred2 (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
