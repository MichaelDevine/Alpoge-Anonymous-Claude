module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial

variable (B : Type*) [CommRing B]

def matrixDef_39 : AuxNs5437 (Fin 1) B where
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

theorem aux_ne_zero_lem_760 [Nontrivial B] :
    (matrixDef_39 B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [matrixDef_39]⟩)
    ⟨0, by simp [matrixDef_39]⟩
  simp [matrixDef_39, X_ne_zero] at this

def finsetDef_243 : Finset (Fin 1) → Unit → auxDef_7772 (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem aux_ne_zero_lem_872 [Nontrivial B] :
    AuxNs3712 1 (finsetDef_243 B) ∧ finsetDef_243 B {0} () ≠ 0 := by
  refine ⟨⟨fun J aux_sym_5952 => ?_, fun J l a ha i hi => ?_⟩, by simp [finsetDef_243]⟩
  · by_contra hc
    exact aux_sym_5952 (funext fun _ => by simp [finsetDef_243, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have aux_sym_5952 : J = {0} := by
      by_contra aux_sym_5952
      simp [finsetDef_243, aux_sym_5952] at ha
    exact absurd (by fin_cases i; simp [aux_sym_5952]) hi

end aux_sym_5167.aux_sym_6953.AuxNs41
