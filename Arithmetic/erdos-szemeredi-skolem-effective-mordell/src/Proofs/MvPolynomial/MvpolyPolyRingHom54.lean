module
public import Mathlib

@[expose] public section

open Polynomial

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def polyCoeffDef_39 (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def mvpolyCoeffDef_19 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def auxDef_521 : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (auxDef_521 S ((N + 1) * N))

def auxDef_5010 (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def auxDef_822 (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def aux_sym_2441 (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end aux_sym_5167.aux_sym_10678.AuxNs3439
