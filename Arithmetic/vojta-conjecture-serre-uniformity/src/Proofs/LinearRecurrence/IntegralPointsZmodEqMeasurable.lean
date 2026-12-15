import Mathlib

noncomputable section
namespace Arithmetic2.IntegralPoints
open MvPolynomial

def zmod_eq_of_measurable_lem (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def Sized2 (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def IsMvpolyPolyAbsEqZeroPred12 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ zmod_eq_of_measurable_lem δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ zmod_eq_of_measurable_lem δ H)

def IsMvpolyPolyAbsExistsPred36 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ zmod_eq_of_measurable_lem δ H

def core_arithmetic_eq_lem_12 (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def IsComputableExistsPred116 : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, core_arithmetic_eq_lem_12 L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, core_arithmetic_eq_lem_12 L x y = 0)

end Arithmetic2.IntegralPoints
