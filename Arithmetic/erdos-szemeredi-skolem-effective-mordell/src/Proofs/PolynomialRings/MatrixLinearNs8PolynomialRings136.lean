module
public import Proofs.MatrixLinear.MatrixLinearNs8MatrixLinear856

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial

variable (B : Type*) [CommRing B]

def polynomialRingsDef_136 : MatrixLinearNs2248 (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem polynomial_rings_ne_zero_lem_284 [Nontrivial B] :
    (polynomialRingsDef_136 B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [polynomialRingsDef_136]⟩)
    ⟨0, by simp [polynomialRingsDef_136]⟩
  simp [polynomialRingsDef_136, X_ne_zero] at this

def polynomialRingsDef_668 : Finset (Fin 1) → Unit → matrixLinearDef_856 (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem polynomial_rings_ne_zero_lem_354 [Nontrivial B] :
    CoreArithmeticNs2174 1 (polynomialRingsDef_668 B) ∧ polynomialRingsDef_668 B {0} () ≠ 0 := by
  refine ⟨⟨fun J matrix_eq_zero_lem_168 => ?_, fun J l a ha i hi => ?_⟩, by simp [polynomialRingsDef_668]⟩
  · by_contra hc
    exact matrix_eq_zero_lem_168 (funext fun _ => by simp [polynomialRingsDef_668, show J ≠ {0} from
                     fun h => hc (by simp [h])])
  · have matrix_eq_zero_lem_168 : J = {0} := by
      by_contra matrix_eq_zero_lem_168
      simp [polynomialRingsDef_668, matrix_eq_zero_lem_168] at ha
    exact absurd (by fin_cases i; simp [matrix_eq_zero_lem_168]) hi

end Arithmetic2.AbelianHeights.MatrixLinearNs8
