import Proofs.General.AuxLemmas407

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MatrixDetNs16

private lemma eq_of_complex_norm_lem_10 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : aux_sym_3547 f y (t • v) = t ^ 2 * aux_sym_3547 f y v := by
  unfold aux_sym_3547
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma aux_le_lem_840 {n : ℕ} {c : ℝ} (hc : 0 < c) {f : AuxStruct22 n → ℝ}
    {y : AuxStruct22 n} (hd : matrixDetComplexDef_14 c f y) (v : AuxStruct22 n) : 0 ≤ aux_sym_3547 f y v := by
  by_contra hneg
  push Not at hneg
  set L := aux_sym_3547 f y v with h_step_47527
  have aux_sym_6589 : v ≠ 0 := by
    rintro rfl
    simp [L, aux_sym_3547] at hneg
  obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_6589 (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, aux_sym_3547 f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with h_step_6211
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have aux_sym_4786 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have aux_sym_4050 : t ^ 2 = T := Real.sq_sqrt aux_sym_4786
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have aux_sym_6395 : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, aux_sym_3547 f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, eq_of_complex_norm_lem_10]
  have h_step_34892 : 1 < c * ‖M.det‖ ^ 2 := by
    rw [aux_sym_6395, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, aux_sym_4050, ← h_step_6211]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have aux_sym_1561 := hd M h_step_34892
  rw [hsum, aux_sym_4050] at aux_sym_1561
  have h_step_43054 : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem aux_lem_32146 (hP : auxDef_10703) {n : ℕ} {Ω : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} {c : ℝ}
    (h_step_54887 : IsOpen Ω) (hw : AuxNs4801 Ω w) (hc : 0 < c) (hd : auxDef_2736 Ω c w) : complexDistDef_23 Ω w := by
  refine (hP n Ω w h_step_54887 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact aux_le_lem_840 hc (hd y hy ψ hψ hmax) v

end aux_sym_5167.AuxNs5459.MatrixDetNs16
