import Proofs.PolynomialRings.PolynomialRingsNs554NormLe740
import Proofs.MatrixLinear.PolynomialRingsNs554Split

set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs554
open MvPolynomial

theorem fin (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) : UniformBounds.IsMvpolyPolyMatrixEventuallyPred := by
  intro Ω R _ _ _ _ _ κ _ _ y D f
  refine matrix_log_supp_eq_lem (fun O i t o q z p => ?_) matrixLinearDef_1116 val_iff_lem_160 eta core_arithmetic_eq_of_matrix_lem_476 f
  have p' : O.valuation (Function.update y i t i) < 1 := by rwa [Function.update_self]
  have q' : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i t) P) = 1 := fun P n v => by
    refine Eq.trans (congrArg _ ?_) (q P n v)
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl
  refine ⟨(propIndicator (O := O) (i := i) (fun c => ?_) (fun j => ?_) (by rwa [Function.update_self]) p' fun P n => ?_).isTranscendenceBasis_of_trdeg_le_of_finite
    f.tb.cardinalMk_eq_trdeg.ge, p', q'⟩
  · have h := o (C c)
    rwa [aeval_C, O.valuation_le_one_iff] at h
  · by_cases n : j = i
    · rw [n]
      exact (O.valuation_le_one_iff _).1 p'.le
    · have h := o (X j)
      rw [Function.update_of_ne n]
      rwa [aeval_X, O.valuation_le_one_iff] at h
  · have h := q' (rename Subtype.val P) (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
      exact j.2 e
    rwa [aeval_rename] at h

end UniformBounds.PolynomialRingsNs554
