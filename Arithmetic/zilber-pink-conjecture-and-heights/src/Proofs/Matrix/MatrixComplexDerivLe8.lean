import Mathlib
import Proofs.Calculus.ComplexDerivNhds2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_2033

theorem aux_decl_373 (h0 : aux_sym_9461) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖aux_sym_8567 z‖ ∧ ‖aux_sym_8567 z‖ ≤ 2 ∧ ‖aux_sym_2418 z‖ ≤ 7 ∧ ‖aux_decl_48 z‖ ≤ 10 ^ 24 ∧ ‖aux_sym_8244 z‖ ≤ 10 ^ 36 ∧
      ‖aux_sym_74 z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := h0.2 z h1
  have aux_sym_838 := Real.pi_gt_three
  have aux_sym_2364 := Real.pi_lt_d4
  have q : ‖aux_sym_1422.aux_sym_2758 z‖ ≤ 1 / 20 := by
    rw [norm_eq_lem_101, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have aux_sym_755 : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ 1 := by
    rw [norm_eq_lem_101, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ := by
    rw [norm_eq_lem_101, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have aux_sym_755 : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at aux_sym_755
    exact aux_sym_755.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : aux_sym_1422.aux_sym_2758 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have aux_sym_4847 : ‖aux_sym_8567 z‖ = ‖aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6)‖ * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have aux_sym_8407 := norm_le_of_complex_lem_83 aux_sym_6438
  have aux_sym_6691 := norm_le_of_complex_lem_109 aux_sym_6438
  have s1 : 1 / 10 ^ 11 ≤ ‖aux_sym_8567 z‖ := by
    rw [aux_sym_4847]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖aux_sym_8567 z‖ ≤ 2 := by
    rw [aux_sym_4847]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have aux_sym_7098 : ‖(aux_sym_8567 z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖aux_sym_2418 z‖ ≤ 7 := by linarith [norm_le_of_complex_lem_83 a1]
  have Q : ‖aux_sym_1855 z‖ ≤ 100 := by linarith [norm_le_of_complex_lem_83 a2]
  have R : ‖aux_sym_3783 z‖ ≤ 1000 := by linarith [norm_le_of_complex_lem_83 a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show aux_decl_48 z = aux_sym_1855 z * (aux_sym_8567 z)⁻¹ * (aux_sym_8567 z)⁻¹ by rw [aux_decl_48]; ring]
    exact (norm_le_lem_142 (norm_le_lem_142 Q aux_sym_7098) aux_sym_7098).trans (by norm_num)
  · rw [show aux_sym_8244 z = aux_sym_3783 z * (aux_sym_8567 z)⁻¹ * (aux_sym_8567 z)⁻¹ * (aux_sym_8567 z)⁻¹ by rw [aux_sym_8244]; ring]
    exact (norm_le_lem_142 (norm_le_lem_142 (norm_le_lem_142 R aux_sym_7098) aux_sym_7098) aux_sym_7098).trans (by norm_num)
  · rw [show aux_sym_74 z = aux_sym_2418 z * (aux_sym_8567 z)⁻¹ by rw [aux_sym_74]; ring]
    exact (norm_le_lem_142 P aux_sym_7098).trans (by norm_num)

theorem aux_sym_3636 {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem aux_sym_7565 {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have aux_sym_6682 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := aux_sym_3636 hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (aux_sym_6682 hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v aux_sym_6589 => ((hx v (aux_sym_6682 aux_sym_6589)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v aux_sym_6589 => aux_sym_3636 hd hM aux_sym_6589) hw hz
    have aux_sym_5555 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at aux_sym_5555
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem aux_sym_2433 (h0 : aux_sym_9461) (hd : complexDerivNormDef_4) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ aux_sym_1422.AuxNs14, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, normDef_36 (complexDef_454 U) 1 x)
    (aux_sym_6598 : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn aux_decl_48 U ∧ ∀ z ∈ U, aux_sym_8244 z ≠ 0) ∨ (InjOn aux_sym_8244 U ∧ ∀ z ∈ U, aux_decl_48 z ≠ 0)) :
    ∃ D, aux_sym_8100 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have aux_sym_6682 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ aux_sym_1422.AuxNs14 := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => aux_sym_7565 (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ aux_sym_1422.AuxNs14, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have aux_sym_1945 : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (aux_sym_6682 hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn aux_sym_1945
    have b := Complex.continuous_im.comp_continuousOn aux_sym_1945
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := aux_sym_10587 isOpen_ball (chh.mono ball_subset_closedBall)
  have h_step_23891 : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : AuxStruct28 (complexDef_454 U) 5 := by
    refine of_complex_lem_182 h0 hd hU (fun z hz => hc z (aux_sym_6682 (h_step_23891 z hz))) (aux_sym_6598 U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (h_step_23891 z hz)).2.2 w (h_step_23891 w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (h_step_23891 z hz)).1)
  have pu : normDef_36 (complexDef_454 U) 1 u := aux_decl_219 (of_complex_lem_959 (hp U) (of_complex_lem_337 1 _)) (of_complex_lem_337 0 _)
  obtain ⟨pr, pi⟩ := aux_lem_32826.1 pu
  have c := aux_sym_1588 (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, aux_sym_1682⟩ := aux_decl_17 h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (aux_sym_60 (aux_sym_2745 2 1) ((pr.mul pr).add (pi.mul pi))) (aux_sym_2745 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => aux_sym_74 z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      of_complex_lem_337 2 _, of_complex_lem_337 2 _, of_complex_lem_337 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), aux_sym_2745 2 0]
    have aux_sym_10669 := aux_sym_6682 (h_step_23891 z hz)
    obtain ⟨-, s2, P, G2, -, aux_sym_5734⟩ := aux_decl_373 h0 (im z aux_sym_10669).1 (im z aux_sym_10669).2
    obtain ⟨-, -, -, -, aux_sym_4711, -, -, aux_sym_8177, -⟩ := h0.1 z (hc z aux_sym_10669)
    have r1 : ‖aux_sym_74 z - aux_sym_74 z₀‖ ≤ 1 / 2 := (aux_sym_3636
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (aux_decl_373 h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (h_step_23891 z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have aux_sym_7014 : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 aux_sym_10669).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (norm_le_lem_142 (norm_le_lem_142 aux_sym_7014 s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have aux_sym_5270 := ((hasDerivAt_id' z).sub_const z₀).fun_mul aux_sym_4711
    have aux_sym_5336 := (aux_sym_5270.mul_const 1).deriv
    have aux_sym_5555 := (aux_sym_5270.fun_mul (aux_sym_8177.sub_const (aux_sym_74 z₀))).deriv
    have aux_sym_6223 : ‖aux_sym_8567 z * aux_sym_74 z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := norm_le_lem_142 s2 aux_sym_5734
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have h_step_46777 : ‖-(aux_sym_74 z ^ 2 + aux_decl_48 z) / 12‖ ≤ 10 ^ 24 := by
      have := aux_sym_6326 (norm_le_lem_142 aux_sym_5734 aux_sym_5734) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have aux_sym_3389 := aux_sym_6326 (norm_le_lem_142 o s2) (norm_le_lem_142 aux_sym_7014 (norm_le_lem_142 (norm_le_lem_142 norm_le_lem_99 s2) aux_sym_6223))
    have aux_sym_8407 := norm_le_lem_142 aux_sym_3389 o
    have aux_sym_6691 := aux_sym_6326 (norm_le_lem_142 aux_sym_3389 r1) (norm_le_lem_142 (norm_le_lem_142 aux_sym_7014 s2) (norm_le_lem_142 (norm_le_lem_142 norm_le_lem_99 s2) h_step_46777))
    rw [← aux_sym_5336] at aux_sym_8407
    rw [← aux_sym_5555] at aux_sym_6691
    have aux_sym_5404 : |(complexDef_343 * aux_sym_2418 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (norm_le_lem_142 ?_ le_rfl)
      have := norm_le_lem_142 norm_le_lem_99 P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have aux_sym_9087 : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (h_step_23891 z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have aux_sym_7089 := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← aux_sym_2410 (du z (hc z aux_sym_10669)), ← deriv_eq_of_complex_lem_25 (du z (hc z aux_sym_10669))] at aux_sym_7089
    have aux_sym_4226 := mul_le_mul_of_nonneg_right (add_le_add aux_sym_8407 aux_sym_6691) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [aux_sym_1682]
  have aux_sym_10669 : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨aux_sym_10669, ?_⟩
  have := (ch z (ball_subset_closedBall aux_sym_10669)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end aux_sym_2033

open aux_sym_2033 in
theorem aux_lem_17048 : aux_sym_9461 → AuxNs249 → complexDerivNormDef_4 → aux_sym_2033 := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := aux_decl_373 h0 (z := z₀) (by linarith) (by linarith)
  have aux_sym_7758 : 6 * (1 / 10 ^ 11) ≤ ‖complexDef_343‖ * ‖aux_sym_8567 z₀‖ := mul_le_mul norm_le_lem_85 s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖aux_sym_8244 z₀‖
  · refine aux_sym_2433 h0 hd h1 h2 (x := aux_decl_48) (x' := fun z => complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ aux_decl_287 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, aux_sym_4711, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (aux_sym_4711.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, aux_sym_8878, -⟩ := aux_decl_373 h0 a b
      have : ‖-aux_sym_8244 z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_le_lem_142 (norm_le_lem_142 norm_le_lem_99 s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have aux_sym_5555 : 1 ≤ ‖aux_decl_48 z₀‖ := by
      by_contra aux_sym_5555
      push Not at k aux_sym_5555
      have aux_sym_7068 := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (aux_decl_48 z₀ ^ 3) (aux_sym_8244 z₀ ^ 2)
      rw [aux_sym_7068, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) aux_sym_5555.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine aux_sym_2433 h0 hd h1 h2 (x := aux_sym_8244) (x' := fun z => complexDef_343 * aux_sym_8567 z * (-aux_decl_48 z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ aux_sym_838 fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, aux_sym_4711, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (aux_sym_4711.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := aux_decl_373 h0 a b
      have : ‖-aux_decl_48 z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := norm_le_lem_142 G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_le_lem_142 (norm_le_lem_142 norm_le_lem_99 s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) aux_sym_5555
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end AuxNs1566.K
