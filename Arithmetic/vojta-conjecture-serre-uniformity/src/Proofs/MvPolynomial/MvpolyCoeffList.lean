import Mathlib

noncomputable section
namespace aux_sym_5167.AuxNs4750
open MvPolynomial

def aux_decl_193 (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def AuxNs302 (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def mvpolyEvalDef_29 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), AuxNs302 f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ aux_decl_193 δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ aux_decl_193 δ H)

def mvpolyEvalDef_31 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), AuxNs302 f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ aux_decl_193 δ H

def aux_decl_15 (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def listDef_52 : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, aux_decl_15 L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, aux_decl_15 L x y = 0)

end aux_sym_5167.AuxNs4750
