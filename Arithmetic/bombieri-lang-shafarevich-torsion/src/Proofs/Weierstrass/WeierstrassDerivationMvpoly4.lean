import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266

open Polynomial WeierstrassCurve.Affine

noncomputable section

section AuxStruct209

variable {aux_sym_1797 : Type*} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

def f (l : aux_sym_1797) : aux_sym_1797[X] := X * (X - 1) * (X - Polynomial.C l)

def aux_decl_67 (l : aux_sym_1797) : aux_sym_1797 := -(1 + l)

def aux_sym_7379 (l : aux_sym_1797) : WeierstrassCurve aux_sym_1797 := { a₁ := 0, a₂ := aux_decl_67 l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] in
theorem aux_lem_21977 {l : aux_sym_1797} (hl : l ≠ 0) : (aux_sym_7379 l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, aux_sym_7379], Or.inl ?_⟩
  simpa [aux_sym_7379] using hl

def aux_sym_390 (l : aux_sym_1797) (hl : l ≠ 0) : (aux_sym_7379 l).toAffine.Point := .some 0 0 (aux_lem_21977 hl)

def aux_sym_10735 {W : WeierstrassCurve.Affine aux_sym_1797} : W.Point → aux_sym_1797
  | .zero => 0
  | .some x _ _ => x

variable (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)

abbrev auxDef_8330 : Set (aux_sym_7379 l).toAffine.Point := (C : Set (aux_sym_7379 l).toAffine.Point) \ {0}

def aux_sym_61 : ℕ := Nat.card C

def aux_sym_10903 : aux_sym_1797 := ∑ᶠ T ∈ auxDef_8330 l C, aux_sym_10735 T

def sf : aux_sym_1797 := ∑ᶠ T ∈ auxDef_8330 l C, (f l).eval (aux_sym_10735 T)

def aux_sym_10647 : aux_sym_1797[X] := ∏ᶠ T ∈ auxDef_8330 l C, (X - Polynomial.C (aux_sym_10735 T))

def polyAlgHomDef (z : RatFunc aux_sym_1797) : RatFunc aux_sym_1797 :=
  algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) z.denom) ^ 2

def aux_sym_2064 : RatFunc aux_sym_1797 :=
  algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (aux_sym_10647 l C)) /
    ((aux_sym_61 l C : RatFunc aux_sym_1797) * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (aux_sym_10647 l C))

def M (z : RatFunc aux_sym_1797) : RatFunc aux_sym_1797 :=
  algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) * z +
    2 * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) * polyAlgHomDef z

def aux_decl_162 : aux_sym_1797 := ∑ᶠ T ∈ auxDef_8330 l C, (derivative (f l)).eval (aux_sym_10735 T)

def aux_decl_177 : aux_sym_1797 :=
  ∑ᶠ T ∈ auxDef_8330 l C, (2 * (f l).eval (aux_sym_10735 T) + aux_sym_10735 T * (derivative (f l)).eval (aux_sym_10735 T))

def g : aux_sym_1797[X] :=
  X ^ 3 + Polynomial.C (aux_decl_67 l) * X ^ 2 + Polynomial.C (l - 5 * aux_decl_162 l C) * X +
    Polynomial.C (-4 * aux_decl_67 l * aux_decl_162 l C - 7 * aux_decl_177 l C)

def aux_sym_6347 : aux_sym_1797[X] :=
  (g l C).comp (Polynomial.C (aux_sym_61 l C : aux_sym_1797) * X - Polynomial.C (aux_decl_67 l / 3)) *
    Polynomial.C (1 / (aux_sym_61 l C : aux_sym_1797) ^ 3)

def Q : aux_sym_1797 := (aux_decl_67 l ^ 2 - 3 * (l - 5 * aux_decl_162 l C)) / (9 * (aux_sym_61 l C : aux_sym_1797) ^ 2)

def R : aux_sym_1797 :=
  (2 * aux_decl_67 l ^ 3 / 27 - aux_decl_67 l * (l - 5 * aux_decl_162 l C) / 3 + (-4 * aux_decl_67 l * aux_decl_162 l C - 7 * aux_decl_177 l C)) /
    (2 * (aux_sym_61 l C : aux_sym_1797) ^ 3)

def p : aux_sym_1797 := (aux_decl_67 l / 3 - aux_sym_10903 l C) / (aux_sym_61 l C : aux_sym_1797)

def P : aux_sym_1797 := p l C + l

def a : aux_sym_1797 := 1 / (2 * l * (l - 1))

def aux_sym_2737 : Fin 5 → aux_sym_1797 := ![l, a l, P l C, Q l C, R l C]

theorem poly_eq_lem_196 (hn : (aux_sym_61 l C : aux_sym_1797) ≠ 0) :
    aux_sym_6347 l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite aux_sym_1797 := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [aux_sym_6347, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] in
theorem poly_alg_hom_eq_lem_9 (q : aux_sym_1797[X]) :
    polyAlgHomDef (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) q) = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative q) := by
  simp [polyAlgHomDef, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end AuxStruct209

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev auxDef_8039 : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := auxDef_8039 ℤ

def aux_sym_6285 : auxDef_8039 k := X 0
def aux_sym_2453 : auxDef_8039 k := X 1
def aux_sym_7821 : auxDef_8039 k := X 2
def auxDef_14107 : auxDef_8039 k := X 3
def auxDef_12785 : auxDef_8039 k := X 4

def e : Derivation k (auxDef_8039 k) (auxDef_8039 k) :=
  (aux_sym_7821 k ^ 2 - auxDef_14107 k) • pderiv 2 + (4 * (aux_sym_7821 k * auxDef_14107 k - auxDef_12785 k)) • pderiv 3 +
    (6 * (aux_sym_7821 k * auxDef_12785 k - auxDef_14107 k ^ 2)) • pderiv 4

def h : Derivation k (auxDef_8039 k) (auxDef_8039 k) :=
  (2 * aux_sym_7821 k) • pderiv 2 + (4 * auxDef_14107 k) • pderiv 3 + (6 * auxDef_12785 k) • pderiv 4

def aux_sym_5926 : Derivation k (auxDef_8039 k) (auxDef_8039 k) := pderiv 2

def aux_sym_2906 : auxDef_8039 k := aux_sym_2453 k * aux_sym_6285 k * (aux_sym_6285 k - 1)

def D : Derivation k (auxDef_8039 k) (auxDef_8039 k) :=
  pderiv 0 - (2 * aux_sym_2453 k ^ 2 * (2 * aux_sym_6285 k - 1)) • pderiv 1 + aux_sym_2453 k • e k + aux_sym_2906 k • aux_sym_5926 k

def aux_sym_6612 : auxDef_8039 k := 2 * aux_sym_6285 k * (aux_sym_6285 k - 1) * aux_sym_2453 k - 1

def AuxNs261 : auxDef_8039 k := auxDef_14107 k ^ 3 - auxDef_12785 k ^ 2

def aux_sym_8606 {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (aux_sym_6612 ℤ) = 0 ∧ aeval y (AuxNs261 ℤ) ≠ 0

theorem aux_eq_lem_6763 : D k (aux_sym_6285 k) = 1 := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aux_eq_lem_12326 : D k (aux_sym_2453 k) = -(2 * aux_sym_2453 k ^ 2 * (2 * aux_sym_6285 k - 1)) := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aux_eq_lem_10204 : D k (aux_sym_7821 k) = aux_sym_2453 k * (aux_sym_7821 k ^ 2 - auxDef_14107 k) + aux_sym_2906 k := by
  simp [D, e, aux_sym_5926, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aux_eq_lem_8468 : D k (auxDef_14107 k) = aux_sym_2453 k * (4 * (aux_sym_7821 k * auxDef_14107 k - auxDef_12785 k)) := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

theorem aux_eq_lem_15099 : D k (auxDef_12785 k) = aux_sym_2453 k * (6 * (aux_sym_7821 k * auxDef_12785 k - auxDef_14107 k ^ 2)) := by
  simp [D, e, aux_sym_5926, aux_sym_2906, aux_sym_6285, aux_sym_2453, aux_sym_7821, auxDef_14107, auxDef_12785, pderiv_X]

end Ring

end

end aux_sym_8266
