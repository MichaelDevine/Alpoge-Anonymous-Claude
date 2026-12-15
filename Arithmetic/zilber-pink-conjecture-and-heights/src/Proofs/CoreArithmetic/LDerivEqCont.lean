import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix NormedSpace
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem has_deriv_eq_of_cont_lem : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem has_deriv_eq_lem_8 {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem core_arithmetic_eq_lem_1180 : exp (-δ) * exp δ = 1 := by
  simpa using has_deriv_eq_lem_8 δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem core_arithmetic_eq_lem_21268 [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using has_deriv_eq_lem_8 δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem core_arithmetic_eq_of_cont_lem_30 : Continuous fun t : 𝕂 => exp (t • δ) := has_deriv_eq_of_cont_lem 𝕂 δ
theorem core_arithmetic_eq_lem_19690 : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (core_arithmetic_eq_lem_1180 𝕂 δ)
variable {δ} in
theorem matrix_eq_lem_780 (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : MatrixLinearNs2814 L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    core_arithmetic_eq_lem_21268 (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, matrix_linear_eq_lem_7480]⟩, fun _ _ => by
      simp only [smul_mulVec, matrix_linear_eq_zero_lem_1314, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, core_arithmetic_eq_lem_19690, one_mul]
end

theorem core_arithmetic_mem_lem_320 (Z : Fin n → 𝕂) : MatrixLinearNs2814 L (exp (ad L 𝕂 Z)) := matrix_eq_lem_780 (matrix_linear_eq_lem_4996 Z)

theorem cont_mem_lem_18 {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (core_arithmetic_eq_of_cont_lem_30 _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := matrix_linear_nonempty_lem_12 L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← matrix_linear_eq_zero_lem_1314]
    exact (core_arithmetic_mem_lem_320 _).matrix_linear_nonempty_lem_12 (core_arithmetic_eq_lem_19690 _) (connectedComponentIn_subset _ _ hy))
  rw [matrix_linear_prop_of_mvpoly_poly_lem_2, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem det_mem_lem_16 (D : PolynomialRingsNs280) (Z : IsPolynomialRingsEqPred490 D.n ℝ) : N.MatrixLinearNs34 D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (core_arithmetic_eq_lem_19690 _), core_arithmetic_mem_lem_320 Z⟩, fun _ => cont_mem_lem_18 Z⟩

end PureShimura.L
