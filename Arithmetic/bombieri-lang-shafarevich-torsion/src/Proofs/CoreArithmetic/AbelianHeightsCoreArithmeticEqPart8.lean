module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

public section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

private lemma core_arithmetic_eq_of_matrix_lem_224 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (z : Fin g → ℂ) :
    ∃ x y : Fin g → ℝ, z = τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im
  have diff_det_eq_of_matrix_lem_6 : IsUnit A.det := isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'
  set x : Fin g → ℝ := A⁻¹ *ᵥ fun j => (z j).im with hx
  have core_arithmetic_eq_of_has_deriv_lem : ∀ v : Fin g → ℝ, ∀ j, ((τ *ᵥ fun k => (v k : ℂ)) j).im = (A *ᵥ v) j := by
    intro v j
    simp [A, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  have hAx : A *ᵥ x = fun j => (z j).im := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.one_mulVec]
  refine ⟨x, fun j => (z j - (τ *ᵥ fun k => (x k : ℂ)) j).re, ?_⟩
  funext j
  apply Complex.ext
  · simp
  · simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [core_arithmetic_eq_of_has_deriv_lem, hAx]

private lemma core_arithmetic_eq_of_matrix_lem_684 {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : Siegel τ) (z : Fin g → ℂ) :
    ∃ x ∈ Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ)), ∃ y ∈ Set.Icc (0 : Fin g → ℝ)
      (fun _ => (K : ℝ)), ∃ p q : Fin g → ℤ,
        z = (τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ)) + (K : ℂ) • matrixMatrixDef_236 τ p q := by
  obtain ⟨x, y, rfl⟩ := core_arithmetic_eq_of_matrix_lem_224 τ hτ z
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have prod_prop_lem : ∀ t : ℝ, 0 ≤ t - K * ⌊t / K⌋ ∧ t - K * ⌊t / K⌋ ≤ K := by
    intro t
    have h1 := Int.floor_le (t / K)
    have h2 := Int.lt_floor_add_one (t / K)
    rw [le_div_iff₀ hK'] at h1
    rw [div_lt_iff₀ hK'] at h2
    constructor <;> nlinarith
  refine ⟨fun j => x j - K * ⌊x j / K⌋, ⟨fun j => (prod_prop_lem (x j)).1, fun j => (prod_prop_lem (x j)).2⟩,
    fun j => y j - K * ⌊y j / K⌋, ⟨fun j => (prod_prop_lem (y j)).1, fun j => (prod_prop_lem (y j)).2⟩,
    fun j => ⌊x j / K⌋, fun j => ⌊y j / K⌋, ?_⟩
  have hxs : (fun j => (x j : ℂ)) = (fun j => ((x j - K * ⌊x j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊x j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have core_arithmetic_eq_lem_9086 : (fun j => (y j : ℂ)) = (fun j => ((y j - K * ⌊y j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊y j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hxs, core_arithmetic_eq_lem_9086]
  rw [matrixMatrixDef_236, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

private lemma core_arithmetic_prop_of_cont_matrix_lem {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : Siegel τ) (H : (Fin g → ℂ) → Fin g → ℂ) (hH : Continuous H)
    (hper : ∀ z p q, H (z + (K : ℂ) • matrixMatrixDef_236 τ p q) = H z) :
    Bornology.IsBounded (Set.range H) := by
  set B := Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ))
  set G : (Fin g → ℝ) × (Fin g → ℝ) → Fin g → ℂ :=
    fun v => τ *ᵥ (fun j => (v.1 j : ℂ)) + fun j => (v.2 j : ℂ)
  have hG : Continuous G := by
    refine Continuous.add (Continuous.matrix_mulVec continuous_const ?_) ?_ <;>
      exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (by fun_prop))
  have hS : IsCompact (G '' (B ×ˢ B)) := (isCompact_Icc.prod isCompact_Icc).image hG
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hH.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx, y, hy, p, q, rfl⟩ := core_arithmetic_eq_of_matrix_lem_684 τ hK hτ z
  rw [hper]
  exact hC _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem core_arithmetic_eq_lem_24646 : IsDiffMatrixExistsPred16 := by
  intro g K τ F hK hτ hF hper
  choose μ hμ using hper
  have matrix_linear_le_lem_250 : ∀ z w, F (z + w) = F z + (F w - F 0) := by
    intro z w
    set H : (Fin g → ℂ) → Fin g → ℂ := fun u => F (u + w) - F u with h_step_hyp_47006
    have h_step_hyp_52890 : Differentiable ℂ H := (hF.comp (differentiable_id.add_const w)).sub hF
    have h_step_hyp_3160 : ∀ u p q, H (u + (K : ℂ) • matrixMatrixDef_236 τ p q) = H u := by
      intro u p q
      simp only [h_step_hyp_47006]
      rw [show u + (K : ℂ) • matrixMatrixDef_236 τ p q + w = u + w + (K : ℂ) • matrixMatrixDef_236 τ p q by
        abel, hμ, hμ]
      abel
    have hb := core_arithmetic_prop_of_cont_matrix_lem τ hK hτ H h_step_hyp_52890.continuous h_step_hyp_3160
    have h0 := h_step_hyp_52890.apply_eq_apply_of_bounded hb z 0
    simp only [h_step_hyp_47006, zero_add] at h0
    rw [← h0]
    abel
  set A : (Fin g → ℂ) → Fin g → ℂ := fun z => F z - F 0 with h_step_hyp_60346
  have h_step_hyp_24772 : ∀ z w, A (z + w) = A z + A w := by
    intro z w
    simp only [h_step_hyp_60346, matrix_linear_le_lem_250 z w]
    abel
  have combinatoricsGraphDef_90 : Differentiable ℂ A := hF.sub_const (F 0)
  set L := (AddMonoidHom.mk' A h_step_hyp_24772).toRealLinearMap combinatoricsGraphDef_90.continuous with h_log_abs_hyp_20
  have h_step_hyp_36432 : ⇑L = A := by
    funext z
    rfl
  have h1 : HasFDerivAt A L 0 := by
    have := L.hasFDerivAt (x := 0)
    rwa [h_step_hyp_36432] at this
  have h2 : HasFDerivAt A ((fderiv ℂ A 0).restrictScalars ℝ) 0 :=
    (combinatoricsGraphDef_90 0).hasFDerivAt.restrictScalars ℝ
  have hL := h1.unique h2
  have h_step_hyp_17798 : ∀ z, A z = fderiv ℂ A 0 z := by
    intro z
    have := congrArg (fun T : (Fin g → ℂ) →L[ℝ] Fin g → ℂ => T z) hL
    simpa [h_step_hyp_36432] using this
  refine ⟨LinearMap.toMatrix' ((fderiv ℂ A 0 : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ), F 0, fun z => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, ← h_step_hyp_17798]
  simp only [h_step_hyp_60346]
  abel

end Arithmetic2.AbelianHeights
