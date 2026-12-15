import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.MatrixLinearNs818

private lemma convex_measure_eq_lem_1946 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : derivDef_60 f y (t • v) = t ^ 2 * derivDef_60 f y v := by
  unfold derivDef_60
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma matrix_linear_le_lem_202 {n : ℕ} {c : ℝ} (hc : 0 < c) {f : Space2 n → ℝ}
    {y : Space2 n} (hd : IsMatrixDetNormLePred2 c f y) (v : Space2 n) : 0 ≤ derivDef_60 f y v := by
  by_contra hneg
  push Not at hneg
  set L := derivDef_60 f y v with h_log_abs_hyp_20
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := by
    rintro rfl
    simp [L, derivDef_60] at hneg
  obtain ⟨j₀, prop_fld_236⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact core_arithmetic_eq_lem_15176 (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, derivDef_60 f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with h_step_hyp_7092
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have val_fld_2864 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have polynomial_rings_eq_lem_2624 : t ^ 2 = T := Real.sq_sqrt val_fld_2864
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have diff_det_eq_of_matrix_lem_6 : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, derivDef_60 f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, convex_measure_eq_lem_1946]
  have h_eq_hyp_6070 : 1 < c * ‖M.det‖ ^ 2 := by
    rw [diff_det_eq_of_matrix_lem_6, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, polynomial_rings_eq_lem_2624, ← h_step_hyp_7092]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have IsSumExistsPred28 := hd M h_eq_hyp_6070
  rw [hsum, polynomial_rings_eq_lem_2624] at IsSumExistsPred28
  have h_mem_hyp_3310 : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem matrix_linear_prop_lem_2486 (hP : IsConvexMeasureIffPred16) {n : ℕ} {Ω : Set (Space2 n)} {w : Space2 n → ℝ} {c : ℝ}
    (h_step_hyp_61992 : IsOpen Ω) (hw : ConvexMeasureNs1542 Ω w) (hc : 0 < c) (hd : IsConvexMeasureMemPred2 Ω c w) : IsConvexMeasureLePred104 Ω w := by
  refine (hP n Ω w h_step_hyp_61992 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact matrix_linear_le_lem_202 hc (hd y hy ψ hψ hmax) v

end Arithmetic2.Hyperbolic.MatrixLinearNs818
