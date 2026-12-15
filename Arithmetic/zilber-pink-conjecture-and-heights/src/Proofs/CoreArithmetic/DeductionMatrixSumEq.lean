import Mathlib
import Proofs.CoreArithmetic.DeductionArithmeticAction

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem matrix_sum_eq_lem_116 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    arithmeticAction K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [arithmeticAction, Algebra.TensorProduct.map_tmul]

theorem core_arithmetic_eq_lem_248 (x : F ⊗[K] M) : arithmeticAction K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [matrix_sum_eq_lem_116]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem core_arithmetic_eq_lem_24950 (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    arithmeticAction K M F (τ * τ') x = arithmeticAction K M F τ (arithmeticAction K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [matrix_sum_eq_lem_116, matrix_sum_eq_lem_116, matrix_sum_eq_lem_116, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem matrix_linear_eq_of_matrix_lem_798 (τ : M ≃ₐ[K] M) (c : F) :
    arithmeticAction K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (arithmeticAction K M F τ).commutes c

theorem core_arithmetic_eq_lem_9748 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    coreArithmeticDef_2570 K M F (τ * τ') x = coreArithmeticDef_2570 K M F τ (coreArithmeticDef_2570 K M F τ' x) := by
  exact Units.ext (core_arithmetic_eq_lem_24950 τ τ' (x : F ⊗[K] M))

theorem bij_abs_eq_lem (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    arithmeticAction K M F (τ ^ i) x = (arithmeticAction K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, core_arithmetic_eq_lem_248, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, core_arithmetic_eq_lem_24950, ih, Function.iterate_succ_apply]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
