import Proofs.MatrixLinear.CoreArithmeticNs1878MatrixLinearEq
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs1878 in
theorem core_arithmetic_eq_lem_16412 : PolynomialRingsNs32 → IsMatrixLinearExistsPred218 := fun _ n r X Y π hp => by
  have matrix_linear_mem_lem_1498 : ∀ y, TensorLiouvilleNs122 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.matrix_linear_mem_lem_1498
  refine ⟨fun c => ⟨⟨_, matrix_linear_iff_lem_1246 π c⟩, fun c' h hc => ⟨artin_galois_prop_lem_1672 matrix_linear_mem_lem_1498 h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => core_arithmetic_eq_lem_17920 fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 h hc hy).1, (matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : TensorLiouvilleNs122 π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.convex_measure_mem_lem_12.2 fun i => (hl i).2.1
    refine ⟨artin_galois_prop_lem_1672 matrix_linear_mem_lem_1498 h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : convexMeasureDef_224 (fun y => core_arithmetic_eq_lem_17920 fun i => ν (π y i)) c' (c' x) = core_arithmetic_eq_lem_17920 fun i => convexMeasureDef_224 ν (c i) (c i (π x i)) := by
      unfold convexMeasureDef_224
      rw [(matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 h hc hx).1, (matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 h hc hx).2, c'.left_inv hx, cont_eq_lem_286, cont_eq_lem_286]
      exact congrArg core_arithmetic_eq_lem_17920 (funext fun i => by rw [(c i).left_inv (h.convex_measure_mem_lem_12.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨matrix_linear_eq_lem_6918 fun i => (q i).1, ?_⟩
    have f := (deriv_eq_of_diff_lem_86 (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg norm_sum_le_lem f).symm
    rw [cont_eq_lem_238, cont_eq_lem_238, funext fun i => (q i).2]
  · rw [hp.g, hp.g, cont_eq_lem_238, diff_deriv_eq_lem_2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [matrix_linear_eq_lem_270]; exact ha _ _
end ProjectiveVarieties.CoreArithmeticNs3214
