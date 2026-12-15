import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428PolynomialRingsNs1822
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {𝕜 : Type} [RCLike 𝕜] {E E' m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

theorem sum_eq_of_matrix_lem_176 [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜)
    (A : Matrix m n 𝕜) : l A = ∑ i, ∑ j, A i j * l (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem matrix_linear_eq_of_matrix_lem_1420 [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) : AnalyticAt 𝕜 (fun y => l (f y)) x := by
  classical
  simp only [fun y => sum_eq_of_matrix_lem_176 l (f y)]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hf i j).fun_mul analyticAt_const

theorem deriv_eq_of_diff_matrix_lem [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (z : E) :
    fderiv 𝕜 (fun y => l (f y)) x z = l (convexMeasureDef_96 𝕜 f x z) := by
  classical
  have h : HasFDerivAt (fun y => ∑ i, ∑ j, f y i j * l (single i j 1))
      (∑ i, ∑ j, l (single i j 1) • fderiv 𝕜 (fun y => f y i j) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hf i j).hasFDerivAt.mul_const _
  simp only [fun y => sum_eq_of_matrix_lem_176 l (f y)]
  rw [h.fderiv, sum_eq_of_matrix_lem_176 l (convexMeasureDef_96 𝕜 f x z)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, convexMeasureDef_96, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrix_linear_mem_of_submodule_lem_138 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (L : Submodule K V) (v : V)
    (h : ∀ l : V →ₗ[K] K, (∀ a ∈ L, l a = 0) → l v = 0) : v ∈ L :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L v).1 fun l hl =>
    h l ((Submodule.mem_dualAnnihilator l).1 hl)

theorem matrix_linear_mem_of_diff_submodule_lem [Fintype m] [Fintype n] (L : Submodule 𝕜 (Matrix m n 𝕜)) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (c : Matrix m n 𝕜) (h : ∀ᶠ y in 𝓝 x, f y - c ∈ L)
    (z : E) : convexMeasureDef_96 𝕜 f x z ∈ L := by
  refine matrix_linear_mem_of_submodule_lem_138 L _ fun l hl => ?_
  have : (fun y => l (f y)) =ᶠ[𝓝 x] fun _ => l c := h.mono fun y hy => by
    have := hl _ hy
    rwa [map_sub, sub_eq_zero] at this
  rw [← deriv_eq_of_diff_matrix_lem l hf, this.fderiv_eq]
  simp

theorem deriv_eq_of_diff_matrix_lem_4 {f : E → Matrix m n 𝕜} {φ : E' → E} {x : E'}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) (φ x)) (hφ : DifferentiableAt 𝕜 φ x) (z : E') :
    convexMeasureDef_96 𝕜 (fun y => f (φ y)) x z = convexMeasureDef_96 𝕜 f (φ x) (fderiv 𝕜 φ x z) := by
  ext i j
  simp only [convexMeasureDef_96, of_apply]
  rw [show (fun y => f (φ y) i j) = (fun y => f y i j) ∘ φ from rfl, fderiv_comp x (hf i j) hφ]
  rfl

theorem complex_analytic_eq_of_matrix_lem_34 {f f' : E → Matrix m n 𝕜} {x : E} (h : ∀ᶠ y in 𝓝 x, f y = f' y) (z : E) :
    convexMeasureDef_96 𝕜 f x z = convexMeasureDef_96 𝕜 f' x z := by
  ext i j
  simp only [convexMeasureDef_96, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (f := fun y => f' y i j) (h.mono fun y hy => by simp only [hy])]
end

end MatrixLinearNs2372.MatrixLinearNs1428
