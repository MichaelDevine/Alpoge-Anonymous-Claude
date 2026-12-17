import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Matrix.MatrixDetComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix NormedSpace
variable {n : ℕ} {L : MatrixSumStruct n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuous_exp_lem_3 : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem aux_sym_1089 {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem aux_lem_1707 : exp (-δ) * exp δ = 1 := by
  simpa using aux_sym_1089 δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem aux_eq_lem_13686 [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using aux_sym_1089 δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem continuous_exp_lem_8 : Continuous fun t : 𝕂 => exp (t • δ) := continuous_exp_lem_3 𝕂 δ
theorem exp_eq_lem_88 : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (aux_lem_1707 𝕂 δ)
variable {δ} in
theorem exp_lem_17 (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : aux_sym_10576 L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    aux_eq_lem_13686 (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, aux_sym_5935]⟩, fun _ _ => by
      simp only [smul_mulVec, aux_sym_8511, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, exp_eq_lem_88, one_mul]
end

theorem exp_lem_16 (Z : Fin n → 𝕂) : aux_sym_10576 L (exp (ad L 𝕂 Z)) := exp_lem_17 (aux_eq_lem_5927 Z)

theorem exp_mem_lem_9 {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ aux_sym_94 L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ aux_sym_94 L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (continuous_exp_lem_8 _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := aux_sym_8060 L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← aux_sym_8511]
    exact (exp_lem_16 _).aux_sym_8060 (exp_eq_lem_88 _) (connectedComponentIn_subset _ _ hy))
  rw [aux_sym_94, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem exp_mem_lem_10 (D : AuxStruct54) (Z : aux_sym_3583 D.n ℝ) : N.AuxNs120 D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (exp_eq_lem_88 _), exp_lem_16 Z⟩, fun _ => exp_mem_lem_9 Z⟩

end aux_sym_6671.L
