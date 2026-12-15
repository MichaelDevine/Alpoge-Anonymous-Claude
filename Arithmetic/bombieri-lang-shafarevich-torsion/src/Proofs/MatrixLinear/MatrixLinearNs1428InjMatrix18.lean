import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private theorem inj_prop_of_matrix_lem_18 {p : Type} [Fintype p] {r : ℕ}
    (B : Matrix p (Fin r) ℤ) (hB : Function.Injective B.mulVec) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hG : (Bᵀ * B).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_25874⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply core_arithmetic_eq_lem_15176
    have h1 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      have h2 : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = 0 := by rw [h_step_hyp_25874, dotProduct_zero]
      rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h2
    have h3 : B *ᵥ v = 0 := dotProduct_self_eq_zero.mp h1
    exact hB (by rw [h3, Matrix.mulVec_zero])
  have h_step_hyp_61504 : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have h4 : (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)
        = (Bᵀ * B).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [h4, ← Int.cast_det]
    exact_mod_cast hG
  intro v w hvw
  have h5 : B.map (Int.cast : ℤ → ℝ) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have core_arithmetic_eq_lem_23628 : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)) *ᵥ (v - w) = 0 := by
    rw [← Matrix.mulVec_mulVec, h5, Matrix.mulVec_zero]
  by_contra coeff_ne_zero_of_val_lem
  exact h_step_hyp_61504 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v - w, sub_ne_zero.mpr coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_23628⟩)

theorem matrix_linear_eq_lem_12512 : ContStruct10 := by
  intro p _ _ Λ
  obtain ⟨r, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ p) Λ
  let B : Matrix p (Fin r) ℤ := Matrix.of fun i j => (bN j : p → ℤ) i
  have hBc : ∀ c : Fin r → ℤ, B *ᵥ c = ((bN.equivFun.symm c : Λ) : p → ℤ) := by
    intro c
    ext i
    simp [B, Module.Basis.equivFun_symm_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      mul_comm]
  have h_inj_hyp_308 : Function.Injective B.mulVec := by
    intro c d h
    rw [hBc, hBc] at h
    exact bN.equivFun.symm.injective (Subtype.ext h)
  have h_step_hyp_40100 : ∀ (X : Matrix (Fin r) (Fin r) ℤ) (k : Fin r),
      B *ᵥ (fun j => X j k) = fun i => (B * X) i k := by
    intro X k
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h_step_hyp_41612 : ∀ X Y : Matrix (Fin r) (Fin r) ℤ, B * X = B * Y → X = Y := by
    intro X Y h
    ext j k
    exact congrFun (h_inj_hyp_308 ((h_step_hyp_40100 X k).trans (h ▸ (h_step_hyp_40100 Y k).symm))) j
  have h_eq_hyp_8270 : ∀ N : Matrix p p ℤ, (∀ b ∈ Λ, N *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, N * B = B * C := by
    intro N hN
    refine ⟨Matrix.of fun j k => bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j, ?_⟩
    ext i k
    have h7 := congrFun (h_step_hyp_40100 (Matrix.of fun j k =>
      bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j) k) i
    rw [← h7]
    change (N * B) i k = (B *ᵥ bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩) i
    rw [hBc, LinearEquiv.symm_apply_apply]
    simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨r, B, ?_, inj_prop_of_matrix_lem_18 B h_inj_hyp_308, ?_⟩
  · intro b
    constructor
    · intro hb
      refine ⟨bN.equivFun ⟨b, hb⟩, ?_⟩
      rw [hBc, LinearEquiv.symm_apply_apply]
    · rintro ⟨c, rfl⟩
      rw [hBc]
      exact (bN.equivFun.symm c).2
  · intro M M' hMM' hΛ
    obtain ⟨C, hC⟩ := h_eq_hyp_8270 M (fun b hb => (hΛ b hb).1)
    obtain ⟨C', hC'⟩ := h_eq_hyp_8270 M' (fun b hb => (hΛ b hb).2)
    refine ⟨C, hC, ?_⟩
    have h_step_hyp_31332 : C * C' = 1 := by
      apply h_step_hyp_41612
      rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← hC', ← Matrix.mul_assoc, hMM',
        Matrix.one_mul, Matrix.mul_one]
    have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det h_step_hyp_31332
    rw [Matrix.det_mul, Matrix.det_one] at diff_det_eq_of_matrix_lem_6
    exact Int.isUnit_sq (isUnit_iff_exists_inv.mpr ⟨_, diff_det_eq_of_matrix_lem_6⟩)

end MatrixLinearNs2372.MatrixLinearNs1428
