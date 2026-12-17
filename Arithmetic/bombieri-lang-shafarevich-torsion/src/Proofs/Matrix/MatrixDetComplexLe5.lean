import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixSubmoduleLinearMapEq8
set_option autoImplicit false

open Filter Topology aux_sym_4033 aux_sym_4033.aux_sym_8701
open Matrix hiding vec
open scoped InnerProductSpace

namespace aux_sym_7646.aux_sym_8701

theorem aux_sym_9033.aux_sym_373 {N D a P k τ c : ℝ} (aux_sym_3759 : 0 < N) (aux_sym_1531 : 0 ≤ D) (h : D ≤ N⁻¹ * (a * P))
    (q : a ^ 2 ≤ N ^ 2 + τ ^ 2 * k + c * N ^ 2) : D ^ 2 * Real.exp (-(k / N ^ 2) * τ ^ 2 - c) ≤ P ^ 2 := by
  have h1 : D ^ 2 ≤ (N⁻¹ * (a * P)) ^ 2 := pow_le_pow_left₀ aux_sym_1531 h 2
  have h2 : a ^ 2 ≤ N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c) := by
    refine q.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg N)))
    field_simp
    ring
  have e : -(k / N ^ 2) * τ ^ 2 - c = -(k / N ^ 2 * τ ^ 2 + c) := by ring
  rw [e, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h1.trans ?_
  calc (N⁻¹ * (a * P)) ^ 2 = P ^ 2 / N ^ 2 * a ^ 2 := by field_simp
    _ ≤ P ^ 2 / N ^ 2 * (N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_3759.ne')]

theorem aux_lem_31254 : matrixDetSubmoduleDef_5 → matrixDetComplexDef_23 → auxDef_6157 := by
  intro _ aux_sym_4711 B _ _ _ n r O θ 𝓗 h s m x hx ne w
  obtain ⟨C, A, Y, C0, -, aux_sym_6754, du, -, ho⟩ := h.frame _ m
  have aux_sym_8639 : ∀ β : Fin r → ℂ, aux_sym_1914 β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  have pos : 0 < ‖ev (x s)‖ := norm_pos_iff.2 fun e => ne (congrArg WithLp.ofLp e)
  have aux_sym_5420 : AnalyticAt ℂ (fun t : ℂ => s + t • w) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have e0 : s + (0 : ℂ) • w = s := by rw [zero_smul, add_zero]
  have nm : ∀ z : ℂ, ‖(Matrix.of fun _ _ : Fin 1 => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * z).det‖ = ‖ev (x s)‖⁻¹ * ‖z‖ := fun z => by
    rw [det_fin_one, Matrix.of_apply, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  refine aux_sym_4711 1 (fun t => Matrix.of fun _ _ => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * ⟪ev (Y (s + t • w) *ᵥ x s), ev (x (s + t • w))⟫_ℂ)
    _ 0 _ (C * ‖w‖ ^ 3) (fun a b => ?_) ?_ ?_ ?_
  · have ho' : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), DifferentiableAt ℂ (fun t => (Y t)ᴴ *ᵥ x t) t := by
      rw [e0]
      exact ho x hx
    exact analyticAt_const.mul ((aux_sym_2246.aux_sym_5950 aux_sym_5420 ho' fun i => star (x s i)).congr (.of_forall fun t => (aux_sym_2246.aux_sym_9570 _ _ _).symm))
  · show 0 < aux_sym_1914 (x (s + (0 : ℂ) • w))
    rw [e0, aux_sym_8639]
    positivity
  · show _ = aux_sym_1914 (x (s + (0 : ℂ) • w))
    rw [nm, e0, aux_sym_6754, one_mulVec, aux_sym_8639, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    field_simp
  · have h_step_3897 : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), AuxNs1177 (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3) := by
      rw [e0]
      exact du
    filter_upwards [aux_sym_5420.continuousAt.eventually h_step_3897] with t d
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)), ?_⟩
    have q := d.2.2 (x s)
    have u : aux_sym_1914 (θ s (s + t • w - s) *ᵥ x s) = ‖t‖ ^ 2 * aux_sym_1914 (θ s w *ᵥ x s) := by
      rw [add_sub_cancel_left, map_smul, smul_mulVec, aux_sym_8639, aux_sym_8639, ← mul_pow, ← norm_smul]
      rfl
    rw [u, add_sub_cancel_left, norm_smul, aux_sym_8639 (x s), aux_sym_8639 (Y _ *ᵥ _), aux_sym_8639 (_ᴴ *ᵥ _)] at q
    rw [nm, aux_sym_8639 (x s), aux_sym_8639 (x (s + t • w)), sub_zero]
    refine aux_sym_9033.aux_sym_373 pos (by positivity) (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)) ?_
    nlinarith [sq_nonneg ‖ev ((θ s (t • w))ᴴ *ᵥ x s)‖]

end aux_sym_7646.aux_sym_8701
