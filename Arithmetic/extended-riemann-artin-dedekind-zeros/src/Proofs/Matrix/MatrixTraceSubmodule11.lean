module

public import Proofs.IntermediateField.IntermediateFieldTraceSubmodule3
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace aux_sym_10207.AuxNs4469

theorem trace_linear_map_of_submodule_lem {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (f : X →ₗ[ℂ] X) (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    LinearMap.trace ℂ X f =
      LinearMap.trace ℂ U (f.restrict hU) + LinearMap.trace ℂ (X ⧸ U) (U.mapQ U f hU) := by
  classical
  let aux_sym_2422 := Module.Free.chooseBasis ℂ U
  let bQ := Module.Free.chooseBasis ℂ (X ⧸ U)
  let b := aux_sym_2422.sumQuot bQ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ aux_sym_2422,
    LinearMap.trace_eq_matrix_trace ℂ bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : f (aux_sym_2422 i : X) ∈ U := hU _ (aux_sym_2422 i).2
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl]
    rw [Module.Basis.sumQuot_repr_inl_of_mem _ _ _ hi]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr]
    rw [← Module.Basis.sumQuot_inr aux_sym_2422 bQ j, Submodule.mapQ_apply]
    rfl

end aux_sym_10207.AuxNs4469
