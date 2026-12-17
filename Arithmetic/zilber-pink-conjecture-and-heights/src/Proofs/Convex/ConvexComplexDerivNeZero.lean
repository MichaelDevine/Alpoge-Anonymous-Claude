import Mathlib
import Proofs.Calculus.ComplexDerivDistEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem ne_zero_of_complex_lem_16 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) : aux_sym_4184 z ≠ 0 := by
  intro e
  have := norm_le_of_complex_lem_106 h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : aux_sym_9461) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : aux_decl_48 z = aux_decl_48 w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have aux_sym_5942 : ‖aux_sym_4184 w - aux_sym_4184 z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => complexDef_343 / 3 * aux_sym_1422.aux_sym_2758 (c / 6) ^ 2 * (aux_decl_48 c - aux_sym_8567 c * aux_sym_8244 c))
      (fun c hc => (deriv_of_complex_lem_32 h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => norm_le_of_complex_lem_7 h0 (le_of_lt hc)) hz hw
  have aux_sym_874 := norm_le_of_complex_lem_106 h0 hz.le
  have aux_sym_9569 := norm_le_of_complex_lem_106 h0 hw.le
  have h_step_17842 := ne_zero_of_complex_lem_16 h0 hz.le
  have aux_sym_5286 := ne_zero_of_complex_lem_16 h0 hw.le
  have aux_sym_6713 : aux_decl_48 z ≠ 0 := by
    intro k
    apply h_step_17842
    simp [aux_sym_4184, k]
  have x1 : ∀ c, aux_sym_1422.aux_sym_2758 (c / 6) ^ 2 = Complex.exp (complexDef_343 * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (complexDef_343 * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [complexDef_343]
    push_cast
    ring
  have key : Complex.exp (complexDef_343 * (w - z) / 3) = aux_sym_4184 w / aux_sym_4184 z := by
    rw [show complexDef_343 * (w - z) / 3 = complexDef_343 * w / 3 - complexDef_343 * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [aux_sym_4184]
    rw [← e, mul_div_mul_left _ _ aux_sym_6713]
  have h_step_8099 : (99 / 100 : ℝ) ≤ ‖aux_sym_4184 z‖ := by linarith [norm_le_of_complex_lem_109 aux_sym_874]
  set η := aux_sym_4184 w / aux_sym_4184 z - 1 with hη
  have h_step_36760 : η = (aux_sym_4184 w - aux_sym_4184 z) / aux_sym_4184 z := by rw [hη]; field_simp
  have h_step_17050 : ‖η‖ ≤ 1 / 2 := by
    rw [h_step_36760, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (aux_sym_4184 w - 1) (aux_sym_4184 z - 1)
    rw [show aux_sym_4184 w - 1 - (aux_sym_4184 z - 1) = aux_sym_4184 w - aux_sym_4184 z by ring] at this
    linarith
  have h_step_25330 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [h_step_36760, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have aux_sym_6589 : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self h_step_17050
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero aux_sym_5286 h_step_17842)
  have aux_sym_538 : Complex.exp (complexDef_343 * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 aux_sym_538
  set v := Complex.log (1 + η)
  have aux_sym_3838 : (complexDef_343 * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [complexDef_343]
    try ring
  have h_step_54294 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← aux_sym_3838, ← h_step_54294, hn]
  have h_step_38209 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have aux_sym_838 := Real.pi_gt_three
  have aux_sym_5336 : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact h_step_38209
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 aux_sym_5336
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have aux_sym_6544 : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast aux_sym_6544
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖complexDef_343 * (w - z) / 3‖ = ‖complexDef_343‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have aux_sym_8753 : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := norm_le_lem_85
    have b : ‖complexDef_343 * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def aux_sym_9820 (z : ℂ) : ℂ := (aux_decl_48 z)⁻¹

theorem deriv_of_complex_lem_29 (h0 : aux_sym_9461) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) (hn : aux_decl_48 z ≠ 0) :
    HasDerivAt aux_sym_9820 (complexDef_343 * aux_sym_8567 z * (aux_sym_8244 z * aux_sym_9820 z * aux_sym_9820 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [aux_sym_9820]
  field_simp
  try ring

theorem of_complex_lem_362 (h0 : aux_sym_9461) (hd : complexDerivNormDef_4) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ aux_sym_1422.AuxNs14) (hi : InjOn aux_decl_48 U)
    (hn2 : ∀ z ∈ U, aux_decl_48 z ≠ 0) (hn3 : ∀ z ∈ U, aux_sym_8244 z ≠ 0) : AuxStruct28 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 9 := by
  have P := of_complex_lem_182 h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have aux_sym_9322 : ∀ z ∈ U, HasDerivAt aux_sym_9820 (complexDef_343 * aux_sym_8567 z * (aux_sym_8244 z * aux_sym_9820 z * aux_sym_9820 z / 3)) z :=
    fun z hz => deriv_of_complex_lem_29 h0 (hs hz) (hn2 z hz)
  have h_step_6283 : DifferentiableOn ℂ aux_sym_9820 U := fun z hz => (aux_sym_9322 z hz).differentiableAt.differentiableWithinAt
  have aux_sym_5283 : (complexDef_454 U).G ⊆ ((complexDef_454 U).aux_decl_76 aux_sym_9820).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, aux_sym_7951 (complexDef_454 U) d f → aux_sym_7951 ((complexDef_454 U).aux_decl_76 aux_sym_9820) d f :=
    fun hf => aux_sym_2033.up (C := complexDef_454 U) (D := (complexDef_454 U).aux_decl_76 aux_sym_9820) subset_rfl aux_sym_5283 hf
  have aux_sym_874 : normDef_36 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 1 aux_sym_9820 := aux_lem_32826.2 ⟨aux_sym_7951.gen (mem_insert _ _),
    aux_sym_7951.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have h_step_9620 : normDef_36 ((complexDef_454 U).aux_decl_76 aux_sym_9820) 1 aux_sym_8244 := fun l => u (aux_sym_838 U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => aux_sym_5283 hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [aux_sym_3094 hU h_step_6283, aux_sym_6749 hU h_step_6283, P.smooth.2 g hg]
  · have x1 := complex_lem_289 (C := complexDef_454 U) (f := aux_decl_48) (by simp [complexDef_454]) (by simp [complexDef_454])
    exact (hd.2.2 (complexDef_454 U) 5 2 P.smooth P.base).2.1 aux_sym_9820 (fun p => aux_decl_48 p.1 * p.2 - 1) (of_complex_deriv_lem_14 hU h_step_6283)
      (of_complex_lem_959 (aux_decl_219 x1 complex_lem_108) (of_complex_lem_337 2 1)) fun z hz => ⟨by simp [aux_sym_9820, hn2 z hz], aux_decl_48 z, hn2 z hz,
        ((hasDerivAt_id (aux_sym_9820 z)).const_mul (aux_decl_48 z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := deriv_of_complex_lem_47 (D := (complexDef_454 U).aux_decl_76 aux_sym_9820) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, aux_sym_9322 z hz⟩)
      (of_complex_lem_446 (fun z => by ring) (of_complex_lem_31 (le_refl 3) (aux_decl_219 (aux_decl_219 (aux_decl_219 h_step_9620 aux_sym_874) aux_sym_874) (of_complex_lem_337 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end aux_sym_8014

end

end AuxNs1566.K
