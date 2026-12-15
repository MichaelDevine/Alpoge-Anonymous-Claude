import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace PolynomialRingsNs922.H

open NumberField ArtinGaloisNs790 SchemesCurvesNs36 Matrix Complex
open CoreArithmeticNs1168.K (V MatrixLinearNs1568 MatrixLinearNs1282 CoreArithmeticNs1748 mvpoly_poly_eq_lem_4 IsConvexMeasureExistsPred2 polynomial_rings_ne_zero_of_matrix_abs_lem sym convex_measure_exists_lem_240)

def CoreArithmeticNs158 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def FewOptimal {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure PolynomialRingsNs1156 (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  convex_measure_exists_lem_240 : ∀ a, convex_measure_exists_lem_240 Ω' (T a) = u *ᵥ convex_measure_exists_lem_240 Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l + (m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l'

def CoreArithmeticNs28 (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = polynomial_rings_ne_zero_of_matrix_abs_lem l

end

variable {L : AlgClosureLoc10} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end PolynomialRingsNs922.H
