import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.AbelianHeights.AbelianHeightsNs332MatrixLinearNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A Complex

lemma exp_norm_abs_le_lem_6 (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma exp_norm_abs_le_lem_26 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma abelian_heights_eq_lem_3176 (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma norm_le_of_abs_lem_6 (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have h_eq_hyp_6708 : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := abelian_heights_eq_lem_3176 (Real.pi * w.re) (Real.pi * w.im)
  rw [← h_eq_hyp_6708] at hsq
  have hpi := Real.pi_pos
  have h_eq_hyp_4598 : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have h_coeff_eq_hyp_48 : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have witt_subspace_eq_lem_336 : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have core_arithmetic_exists_lem_182 : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) h_coeff_eq_hyp_48 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma norm_le_lem_106 (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := norm_le_of_abs_lem_6 (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma exp_norm_le_lem_116 (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := exp_norm_abs_le_lem_26 ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section CoreArithmeticNs1216

variable (L : PeriodPair)

lemma abelian_heights_ne_zero_lem_304 (hL : CombinatoricsGraphNs10 L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma abelian_heights_le_lem_324 (hL : CombinatoricsGraphNs10 L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma abs_le_lem_1656 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma norm_le_lem_178 (hL : CombinatoricsGraphNs10 L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := abs_le_lem_1656 a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def CoreArithmeticNs3170 (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma abelian_heights_eq_lem_1796 (hL : CombinatoricsGraphNs10 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : CoreArithmeticNs3170 ℓ (L.ω₂ / L.ω₁) := by
  have hi := abelian_heights_le_lem_324 L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := norm_le_lem_178 L hL a b h

lemma abelian_heights_prop_of_norm_lem_2 (hL : CombinatoricsGraphNs10 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    CoreArithmeticNs3170 ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := abelian_heights_ne_zero_lem_304 L hL
  have hi := abelian_heights_le_lem_324 L hL
  set τ := L.ω₂ / L.ω₁ with h_step_hyp_22742
  have h_le_hyp_8702 : τ ≠ 0 := div_ne_zero polynomial_rings_not_lem_24 n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [h_step_hyp_22742, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr h_le_hyp_8702
  have core_arithmetic_eq_of_has_deriv_lem_2 : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have core_arithmetic_eq_of_has_deriv_lem : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := norm_le_lem_178 L hL b a h.symm
    have h_step_hyp_34902 : 0 < ‖τ‖ := norm_pos_iff.mpr h_le_hyp_8702
    rw [div_le_div_iff₀ (by linarith) h_step_hyp_34902]
    nlinarith

lemma abelian_heights_eq_lem_2282 (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma abelian_heights_eq_lem_1016 (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end CoreArithmeticNs1216

section Blocks

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

lemma norm_iff_lem_14 (i : Fin 4) :
    Λ.abelianHeightsDef_634 i ≠ 0 ∧
    (∀ z, z ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice ↔ ∃ a b : ℤ, z = Λ.abelianHeightsDef_634 i * (a + b * abelianHeightsDef_232 Λ i)) ∧
    ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₁‖ ≤ ‖Λ.abelianHeightsDef_634 i‖ ∧ CombinatoricsGraphNs10 (Λ.core_arithmetic_eq_lem_17920 i) := by
  have r1 := Λ.sum_eq_zero_of_det_lem
  have r2 := Λ.witt_subspace_eq_zero_of_sum_lem_4
  obtain ⟨a1, a2⟩ := abelian_heights_ne_zero_lem_304 _ r1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_ne_zero_lem_304 _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have log_sum_prod_exists_lem : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr mvpoly_poly_eq_lem_1986), one_mul] at this; exact this
  fin_cases i <;> simp only [AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.core_arithmetic_eq_lem_17920, abelianHeightsDef_232] <;> norm_num
  · exact ⟨a1, abelian_heights_eq_lem_2282 _ a1, r1⟩
  · exact ⟨a2, abelian_heights_eq_lem_1016 _ a2, m1, r1⟩
  · exact ⟨mvpoly_poly_eq_lem_1986, abelian_heights_eq_lem_2282 _ mvpoly_poly_eq_lem_1986, r2⟩
  · exact ⟨polynomial_rings_eq_lem_4406, abelian_heights_eq_lem_1016 _ polynomial_rings_eq_lem_4406, log_sum_prod_exists_lem, r2⟩

lemma abelian_heights_prop_of_norm_lem (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : CoreArithmeticNs3170 ℓ (abelianHeightsDef_232 Λ i) := by
  fin_cases i <;> simp only [abelianHeightsDef_232] <;> norm_num
  · exact abelian_heights_eq_lem_1796 _ Λ.sum_eq_zero_of_det_lem ℓ hℓ
  · exact abelian_heights_prop_of_norm_lem_2 _ Λ.sum_eq_zero_of_det_lem ℓ hℓ h1
  · exact abelian_heights_eq_lem_1796 _ Λ.witt_subspace_eq_zero_of_sum_lem_4 ℓ hℓ
  · exact abelian_heights_prop_of_norm_lem_2 _ Λ.witt_subspace_eq_zero_of_sum_lem_4 ℓ hℓ h2

lemma matrix_linear_ne_zero_lem_112 (i : Fin 4) : (abelianHeightsDef_232 Λ i).im ≠ 0 := by
  have := abelian_heights_prop_of_norm_lem Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

lemma card_abs_le_lem_114 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma abs_le_lem_1682 (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)) :
    |(k : ℝ) * (abelianHeightsDef_232 Λ i).im| ≤ A.abelianHeightsDef_498 ℓ + 2 := by
  have hI : 0 < |(abelianHeightsDef_232 Λ i).im| := abs_pos.mpr (matrix_linear_ne_zero_lem_112 Λ i)
  have hY : 0 ≤ A.abelianHeightsDef_498 ℓ + 2 := by unfold A.abelianHeightsDef_498; positivity
  have hK : ((A.MatrixLinearNs650 Λ ℓ i : ℕ) : ℝ) ≤ (A.abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.MatrixLinearNs650 Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(abelianHeightsDef_232 Λ i).im| ≤ (A.abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im| * |(abelianHeightsDef_232 Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.abelianHeightsDef_498 ℓ + 2 := by field_simp

lemma abelian_heights_mem_of_abs_lem (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (abelianHeightsDef_232 Λ i).im| < A.abelianHeightsDef_498 ℓ + 2) :
    b ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i) := by
  have hI : 0 < |(abelianHeightsDef_232 Λ i).im| := abs_pos.mpr (matrix_linear_ne_zero_lem_112 Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.MatrixLinearNs650 Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma matrix_linear_prop_of_poly_inj_lem (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : CoreArithmeticNs3170 ℓ (abelianHeightsDef_232 Λ i)) :
    (2 * A.MatrixLinearNs650 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.abelianHeightsDef_498 ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(abelianHeightsDef_232 Λ i).im| := abs_pos.mpr (matrix_linear_ne_zero_lem_112 Λ i)
  have hY : 0 ≤ A.abelianHeightsDef_498 ℓ + 2 := by unfold A.abelianHeightsDef_498; positivity
  have hK : ((A.MatrixLinearNs650 Λ ℓ i : ℕ) : ℝ) ≤ (A.abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im| ≤ (A.abelianHeightsDef_498 ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have h_le_hyp_9212 : 9 ≤ A.abelianHeightsDef_498 ℓ := by
    unfold A.abelianHeightsDef_498; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma deriv_eq_lem_754 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    prodDef_48 Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)).card * prodDef_48 Λ ℓ i ζ := by
  unfold prodDef_48
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * abelianHeightsDef_232 Λ i) = (Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma abelian_heights_eq_lem_3004 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    prodDef_48 Λ ℓ i (ζ + 1) ^ 2 = prodDef_48 Λ ℓ i ζ ^ 2 := by
  rw [deriv_eq_lem_754, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma abelian_heights_eq_zero_lem_172 (i : Fin 4) : Λ.abelianHeightsDef_634 i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice :=
  ((norm_iff_lem_14 Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma abelian_heights_eq_lem_308 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : CombinatoricsGraphNs800 Λ ℓ i (ζ + 1) = CombinatoricsGraphNs800 Λ ℓ i ζ := by
  have core_arithmetic_eq_lem_15176 := abelian_heights_eq_zero_lem_172 Λ i
  have e : Λ.abelianHeightsDef_634 i * (ζ + 1) = Λ.abelianHeightsDef_634 i * ζ + Λ.abelianHeightsDef_634 i := by ring
  have hiff : Λ.abelianHeightsDef_634 i * (ζ + 1) ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice ↔ Λ.abelianHeightsDef_634 i * ζ ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h core_arithmetic_eq_lem_15176, fun h => Submodule.add_mem _ h core_arithmetic_eq_lem_15176⟩
  unfold CombinatoricsGraphNs800
  by_cases h : Λ.abelianHeightsDef_634 i * ζ ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => prodDef_48 Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)).card * prodDef_48 Λ ℓ i z :=
      funext fun z => deriv_eq_lem_754 Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, abelian_heights_eq_lem_3004]
    unfold AbelianHeightsNs22.abelianHeightsDef_14
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.core_arithmetic_eq_lem_17920 i) (Λ.abelianHeightsDef_634 i * ζ) ⟨_, core_arithmetic_eq_lem_15176⟩]

end Factors

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

theorem abelian_heights_eq_lem_68 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbelianHeightsEqPred240 := fun l Λ ℓ i ζ =>
  ⟨abelian_heights_eq_lem_3004 Λ ℓ i ζ, abelian_heights_eq_lem_308 Λ ℓ i ζ⟩

theorem AbelianHeightsBlocksNs.abelian_heights_le_lem_1110 (h2f : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbsLePred80 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.prop_fld_20
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := abelian_heights_prop_of_norm_lem Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, matrix_linear_prop_of_poly_inj_lem Λ ℓ H.prop_fld_20 i hg⟩

theorem AbelianHeightsBlocksNs.abelian_heights_le_lem_926 (h2f : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred32 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.prop_fld_20
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := abelian_heights_prop_of_norm_lem Λ ℓ (by linarith) t1 t2 i
  have hc := matrix_linear_prop_of_poly_inj_lem Λ ℓ H.prop_fld_20 i hg
  have h_ne_zero_hyp_608 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i))‖ := by
    intro k _
    have h2 := norm_le_lem_106 (ζ - k * abelianHeightsDef_232 Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * abelianHeightsDef_232 Λ i =
          2 * (1 / 2 - (n + k * abelianHeightsDef_232 Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * abelianHeightsDef_232 Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * abelianHeightsDef_232 Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * abelianHeightsDef_232 Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold prodDef_48
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [card_abs_le_lem_114] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A

lemma mvpoly_poly_supp_mem_lem_46 {l : ℂ} (Λ : AbelianHeightsNs22 l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.IsSuppAbsLePred z) (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.abelianHeightsDef_14 i (z i) ^ (m i) := by
  rw [mvpolyPolyDef_1246, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

theorem abelian_heights_le_lem_616 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsMvpolyPolyDegLtPred := by
  intro l Λ ℓ F t s IsPolyCoeffNatDegLePred6 h_step_hyp_59630
  rw [mvpoly_poly_supp_mem_lem_46, Finset.mul_sum, mvpolyPolySuppDef_78]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ AbelianHeightsNs446.MatrixLinearNs1640.abelianHeightsDef_396 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (IsPolyCoeffNatDegLePred6 i).le
  rw [CombinatoricsGraphNs800, if_neg (h_step_hyp_59630 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A Filter Topology

section IsAnalyticCoeffEqPred

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (i : Fin 4)

lemma diff_abs_eq_zero_lem : Differentiable ℂ (prodDef_48 Λ ℓ i) := by
  unfold prodDef_48; fun_prop

lemma core_arithmetic_eq_lem_11868 (h_step_hyp_4124 : ℂ) (h : Λ.abelianHeightsDef_634 i * h_step_hyp_4124 ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice) (hI : |h_step_hyp_4124.im| < A.abelianHeightsDef_498 ℓ + 2) :
    prodDef_48 Λ ℓ i h_step_hyp_4124 = 0 := by
  obtain ⟨a, b, hab⟩ := ((norm_iff_lem_14 Λ i).2.1 _).mp h
  have hz : h_step_hyp_4124 = a + b * abelianHeightsDef_232 Λ i := mul_left_cancel₀ (norm_iff_lem_14 Λ i).1 hab
  have hb := abelian_heights_mem_of_abs_lem Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold prodDef_48
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * abelianHeightsDef_232 Λ i - b * abelianHeightsDef_232 Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma abelian_heights_eventually_lem_4 (h_step_hyp_4124 : ℂ) : ∀ᶠ ζ in 𝓝 h_step_hyp_4124,
    Λ.abelianHeightsDef_634 i * ζ ∉ ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ) \ {Λ.abelianHeightsDef_634 i * h_step_hyp_4124} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.core_arithmetic_eq_lem_17920 i).compl_lattice_sdiff_singleton_mem_nhds (Λ.abelianHeightsDef_634 i * h_step_hyp_4124))

lemma diff_eq_of_abs_lem (h_step_hyp_4124 : ℂ) (hI : |h_step_hyp_4124.im| < A.abelianHeightsDef_498 ℓ + 2) : DifferentiableAt ℂ (CombinatoricsGraphNs800 Λ ℓ i) h_step_hyp_4124 := by
  have hϖ := (norm_iff_lem_14 Λ i).1
  by_cases h : Λ.abelianHeightsDef_634 i * h_step_hyp_4124 ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice
  · have hS0 := core_arithmetic_eq_lem_11868 Λ ℓ i h_step_hyp_4124 h hI
    have heq : CombinatoricsGraphNs800 Λ ℓ i =ᶠ[𝓝 h_step_hyp_4124] fun ζ => (dslope (prodDef_48 Λ ℓ i) h_step_hyp_4124 ζ) ^ 2 / Λ.abelianHeightsDef_634 i ^ 2 *
        ((Λ.abelianHeightsDef_634 i * ζ - Λ.abelianHeightsDef_634 i * h_step_hyp_4124) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.core_arithmetic_eq_lem_17920 i) (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) (Λ.abelianHeightsDef_634 i * ζ) + 1 -
          (Λ.abelianHeightsDef_634 i * ζ - Λ.abelianHeightsDef_634 i * h_step_hyp_4124) ^ 2 / (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) ^ 2) -
        prodDef_48 Λ ℓ i ζ ^ 2 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3) := by
      filter_upwards [abelian_heights_eventually_lem_4 Λ i h_step_hyp_4124] with ζ hζ
      by_cases hz : ζ = h_step_hyp_4124
      · subst hz
        rw [CombinatoricsGraphNs800, if_pos h, dslope_same, hS0]
        simp
      · have coeff_ne_zero_of_val_lem : Λ.abelianHeightsDef_634 i * ζ ≠ Λ.abelianHeightsDef_634 i * h_step_hyp_4124 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.abelianHeightsDef_634 i * ζ ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := fun hm => hζ ⟨hm, coeff_ne_zero_of_val_lem⟩
        rw [CombinatoricsGraphNs800, if_neg hn]
        have h_step_hyp_58522 := (Λ.core_arithmetic_eq_lem_17920 i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) h (Λ.abelianHeightsDef_634 i * ζ)
        rw [if_neg coeff_ne_zero_of_val_lem] at h_step_hyp_58522
        have artin_galois_eq_lem_3870 := sub_smul_dslope (prodDef_48 Λ ℓ i) h_step_hyp_4124 ζ
        rw [hS0, sub_zero, smul_eq_mul] at artin_galois_eq_lem_3870
        simp only [AbelianHeightsNs22.abelianHeightsDef_14]
        rw [← h_step_hyp_58522, ← artin_galois_eq_lem_3870]
        field_simp
    rw [heq.differentiableAt_iff]
    have h_step_hyp_20084 : DifferentiableAt ℂ (dslope (prodDef_48 Λ ℓ i) h_step_hyp_4124) h_step_hyp_4124 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (diff_abs_eq_zero_lem Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.core_arithmetic_eq_lem_17920 i) (Λ.abelianHeightsDef_634 i * h_step_hyp_4124))
        (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) := ((Λ.core_arithmetic_eq_lem_17920 i).analyticAt_weierstrassPExcept _).differentiableAt
    have matrixLinearDef_1242 : DifferentiableAt ℂ (fun ζ : ℂ => Λ.abelianHeightsDef_634 i * ζ) h_step_hyp_4124 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.core_arithmetic_eq_lem_17920 i) (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) (Λ.abelianHeightsDef_634 i * ζ)) h_step_hyp_4124 :=
      hP.comp h_step_hyp_4124 matrixLinearDef_1242
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.abelianHeightsDef_634 i * ζ - Λ.abelianHeightsDef_634 i * h_step_hyp_4124) ^ 2) h_step_hyp_4124 :=
      (matrixLinearDef_1242.sub_const _).pow 2
    exact (((h_step_hyp_20084.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((diff_abs_eq_zero_lem Λ ℓ i h_step_hyp_4124).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 h_step_hyp_4124, Λ.abelianHeightsDef_634 i * ζ ∉ ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.core_arithmetic_eq_lem_17920 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : CombinatoricsGraphNs800 Λ ℓ i =ᶠ[𝓝 h_step_hyp_4124] fun ζ => prodDef_48 Λ ℓ i ζ ^ 2 * Λ.abelianHeightsDef_14 i (Λ.abelianHeightsDef_634 i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold CombinatoricsGraphNs800; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i)) (Λ.abelianHeightsDef_634 i * h_step_hyp_4124) :=
      (Λ.core_arithmetic_eq_lem_17920 i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.core_arithmetic_eq_lem_17920 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [AbelianHeightsNs22.abelianHeightsDef_14]
    exact ((diff_abs_eq_zero_lem Λ ℓ i h_step_hyp_4124).pow 2).mul
      ((hP.comp h_step_hyp_4124 (differentiableAt_id.const_mul _)).sub_const _)

end IsAnalyticCoeffEqPred

lemma norm_le_lem_1158 {l : ℂ} (Λ : AbelianHeightsNs22 l) : ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.logExpDef_12
    have hf : AbelianHeightsNs446.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [AbelianHeightsNs446.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [polyDef_8] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := AbelianHeightsNs446.MatrixLinearNs1640.core_arithmetic_eq_lem_16336 Λ.L1 Λ.sum_eq_zero_of_det_lem
  have artin_galois_exists_of_submodule_matrix_lem := (AbelianHeightsNs446.MatrixLinearNs1640.core_arithmetic_eq_lem_8138 Λ.L1 Λ.sum_eq_zero_of_det_lem).2
  have matrix_linear_exists_lem_288 : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (abelian_heights_ne_zero_lem_304 _ Λ.sum_eq_zero_of_det_lem).1) (artin_galois_exists_of_submodule_matrix_lem w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have det_eq_lem_132 : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) matrix_linear_exists_lem_288 det_eq_lem_132
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum matrix_linear_exists_lem_288 hs1 det_eq_lem_132
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : AbelianHeightsNs446.polynomial_rings_le_lem_2 l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have h_le_hyp_9880 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : AbelianHeightsNs446.polynomial_rings_le_lem_2 l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (i : Fin 4)

lemma norm_eq_lem_194 (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma matrix_linear_le_lem_1804 (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2)) := by
  refine (exp_norm_abs_le_lem_6 _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i)).im = Real.pi * (ζ.im - k * (abelianHeightsDef_232 Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_le_lem_1682 Λ ℓ i k hk
  have := abs_sub ζ.im (k * (abelianHeightsDef_232 Λ i).im)
  nlinarith [Real.pi_pos]

lemma exp_norm_abs_le_lem_38 (ζ : ℂ) :
    ‖prodDef_48 Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))) := by
  unfold prodDef_48
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => matrix_linear_le_lem_1804 Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, card_abs_le_lem_114, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma exp_norm_abs_le_lem_50 (ζ h_step_hyp_4124 : ℂ) (h0 : Λ.abelianHeightsDef_634 i * h_step_hyp_4124 ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (hI0 : |h_step_hyp_4124.im| < A.abelianHeightsDef_498 ℓ + 2) (hd : ‖ζ - h_step_hyp_4124‖ ≤ 1 / 2) :
    ‖prodDef_48 Λ ℓ i ζ‖ ≤
      30 * ‖ζ - h_step_hyp_4124‖ * Real.exp ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((norm_iff_lem_14 Λ i).2.1 _).mp h0
  have hz : h_step_hyp_4124 = a + b * abelianHeightsDef_232 Λ i := mul_left_cancel₀ (norm_iff_lem_14 Λ i).1 hab
  have hb := abelian_heights_mem_of_abs_lem Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.abelianHeightsDef_498; positivity)
  unfold prodDef_48
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * abelianHeightsDef_232 Λ i))‖ ≤ 30 * ‖ζ - h_step_hyp_4124‖ := by
    have e : ζ - b * abelianHeightsDef_232 Λ i = (ζ - h_step_hyp_4124) + a := by rw [hz]; ring
    rw [e, norm_eq_lem_194]
    refine (exp_norm_le_lem_116 _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have matrix_linear_eq_lem_6442 : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - h_step_hyp_4124)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * abelianHeightsDef_232 Λ i))‖ ≤
        Real.exp ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.MatrixLinearNs650 Λ ℓ i : ℤ)) (A.MatrixLinearNs650 Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => matrix_linear_le_lem_1804 Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.MatrixLinearNs650 Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, card_abs_le_lem_114]; rfl
      _ ≤ B ^ (2 * A.MatrixLinearNs650 Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - h_step_hyp_4124‖ * Real.exp ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma exp_norm_abs_le_lem_14 (ζ : ℂ) (hI : |ζ.im| ≤ A.abelianHeightsDef_498 ℓ + 3 / 2) (hn : Λ.abelianHeightsDef_634 i * ζ ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₂ / (Λ.core_arithmetic_eq_lem_17920 i).ω₁‖ ≤ ℓ) :
    ‖CombinatoricsGraphNs800 Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2)))) *
      (900 * ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₁‖⁻¹ ^ 2 +
        ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3) := by
  obtain ⟨hϖ, h_step_hyp_7594, h_step_hyp_49914, h_step_hyp_26672⟩ := norm_iff_lem_14 Λ i
  set L := Λ.core_arithmetic_eq_lem_17920 i with hL
  set ϖ := Λ.abelianHeightsDef_634 i with h_step_hyp_1674
  set P := (2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2)) with h_step_hyp_50862
  set W := ‖L.ω₁‖⁻¹ with hW
  have h_eq_hyp_6882 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (abelian_heights_ne_zero_lem_304 L h_step_hyp_26672).1
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  have h_norm_le_hyp_20 : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ h_eq_hyp_6882 h_step_hyp_49914
  have h_norm_lt_hyp_78 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, h_step_hyp_37684⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with h_step_hyp_5108
  have h_step_hyp_21172 : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have h_step_hyp_47996 : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [h_step_hyp_37684, dist_eq_norm, dist_eq_norm] at h1
    rw [h_step_hyp_5108, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2174 L h_step_hyp_26672 z h_step_hyp_21172 h_step_hyp_47996
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [h_step_hyp_5108]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.abelianHeightsDef_14 i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3) := by
    unfold AbelianHeightsNs22.abelianHeightsDef_14
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have matrix_linear_le_lem_2088 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have matrix_linear_lt_lem_352 : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := exp_norm_abs_le_lem_38 Λ ℓ i ζ
  rw [← h_step_hyp_50862] at hS
  have hS2 : ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have h_step_hyp_45532 : ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr h_step_hyp_21172) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖prodDef_48 Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set h_step_hyp_4124 := y / ϖ with prop_fld_972
      have hy0 : ϖ * h_step_hyp_4124 = y := by rw [prop_fld_972]; field_simp
      have hd : ‖ζ - h_step_hyp_4124‖ = ‖z‖ / ‖ϖ‖ := by
        rw [h_step_hyp_5108, ← hy0, ← mul_sub, norm_mul]; field_simp
      have has_deriv_eq_lem_62 : ‖ζ - h_step_hyp_4124‖ < 1 / 2 := by rw [hd, div_lt_iff₀ h_norm_lt_hyp_78]; linarith
      have hI0 : |h_step_hyp_4124.im| < A.abelianHeightsDef_498 ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - h_step_hyp_4124)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub h_step_hyp_4124.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have h_eq_hyp_7924 := exp_norm_abs_le_lem_50 Λ ℓ i ζ h_step_hyp_4124 (by rw [hy0]; exact hy) hI0 has_deriv_eq_lem_62.le
      rw [← h_step_hyp_50862] at h_eq_hyp_7924
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - h_step_hyp_4124‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - h_step_hyp_4124‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr h_step_hyp_21172) h_norm_lt_hyp_78
      have : ‖prodDef_48 Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖prodDef_48 Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - h_step_hyp_4124‖⁻¹ = ‖prodDef_48 Λ ℓ i ζ‖ * ‖ζ - h_step_hyp_4124‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - h_step_hyp_4124‖ * Real.exp P = 30 * Real.exp P * ‖ζ - h_step_hyp_4124‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold CombinatoricsGraphNs800
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 * ‖Λ.abelianHeightsDef_14 i (ϖ * ζ)‖
      ≤ ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3)) := by gcongr
    _ = ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖AbelianHeightsNs446.polynomial_rings_le_lem_2 l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A Filter Topology

lemma abelian_heights_le_lem_542 (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma exp_le_lem_470 (ℓ W CoreArithmeticNs1616 A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (val_fld_3716 : 0 ≤ CoreArithmeticNs1616) (h_exp_le_hyp_74 : CoreArithmeticNs1616 ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * CoreArithmeticNs1616 ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have h_step_hyp_9322 : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have val_fld_2744 : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have h_le_hyp_9880 : CoreArithmeticNs1616 ^ 4 ≤ Q := by
    calc CoreArithmeticNs1616 ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ val_fld_3716 h_exp_le_hyp_74 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have h_le_hyp_4234 : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have val_fld_2980 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs Filter Topology

theorem AbelianHeightsBlocksNs.abelian_heights_le_lem_1018 (h_step_hyp_2120 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsExpNormLePred4) (h2f : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsDiffOnDiffExpLePred2 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.prop_fld_20
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h_step_hyp_2120 l Λ ℓ K1 ι l1 r H
  have hg := abelian_heights_prop_of_norm_lem Λ ℓ (by linarith) t1 t2 i
  have hc := matrix_linear_prop_of_poly_inj_lem Λ ℓ H.prop_fld_20 i hg
  have h_eq_hyp_8288 : ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₂ / (Λ.core_arithmetic_eq_lem_17920 i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [AbelianHeightsNs22.core_arithmetic_eq_lem_17920] using t1 | simpa [AbelianHeightsNs22.core_arithmetic_eq_lem_17920] using t2
  have h_step_hyp_44912 : ‖(Λ.core_arithmetic_eq_lem_17920 i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [AbelianHeightsNs22.core_arithmetic_eq_lem_17920] using e1 | simpa [AbelianHeightsNs22.core_arithmetic_eq_lem_17920] using e2
  have hY : 100 ≤ A.abelianHeightsDef_498 ℓ := by
    unfold A.abelianHeightsDef_498; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := exp_le_lem_470 ℓ _ _ _ hl (by positivity) h_step_hyp_44912 (by positivity) e1 (norm_le_lem_1158 Λ)
  have hϖ := (norm_iff_lem_14 Λ i).1
  refine ⟨fun ζ hζ => (diff_eq_of_abs_lem Λ ℓ i ζ (by have : |ζ.im| ≤ A.abelianHeightsDef_498 ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := exp_norm_abs_le_lem_38 Λ ℓ i ζ
    have hN := abelian_heights_le_lem_542 ℓ (A.abelianHeightsDef_498 ℓ) (A.MatrixLinearNs650 Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.abelianHeightsDef_498 ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (diff_eq_of_abs_lem Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖CombinatoricsGraphNs800 Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖CombinatoricsGraphNs800 Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.abelianHeightsDef_634 i * z ∉ ((Λ.core_arithmetic_eq_lem_17920 i).lattice : Set ℂ) \ {Λ.abelianHeightsDef_634 i * ζ} :=
      nhdsWithin_le_nhds (abelian_heights_eventually_lem_4 Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.abelianHeightsDef_498 ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.abelianHeightsDef_498 ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z coeff_ne_zero_of_val_lem hnl core_arithmetic_eq_of_has_deriv_lem
    have hn : Λ.abelianHeightsDef_634 i * z ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice :=
      fun hm => hnl ⟨hm, fun he => coeff_ne_zero_of_val_lem (mul_left_cancel₀ hϖ he)⟩
    have hb := exp_norm_abs_le_lem_14 Λ ℓ i z core_arithmetic_eq_of_has_deriv_lem.le hn (by linarith) h_eq_hyp_8288
    have hN := abelian_heights_le_lem_542 ℓ (A.abelianHeightsDef_498 ℓ) (A.MatrixLinearNs650 Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) core_arithmetic_eq_of_has_deriv_lem.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.abelianHeightsDef_498 ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.MatrixLinearNs650 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.abelianHeightsDef_498 ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A Filter Topology

section MatrixLinearNs1182

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ)

lemma card_norm_le_of_coeff_lem (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.abelianHeightsDef_634 i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := abelian_heights_ne_zero_lem_304 _ Λ.sum_eq_zero_of_det_lem
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abelian_heights_ne_zero_lem_304 _ Λ.witt_subspace_eq_zero_of_sum_lem_4
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.sum_eq_zero_of_det_lem.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have log_sum_prod_exists_lem : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.witt_subspace_eq_zero_of_sum_lem_4.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr mvpoly_poly_eq_lem_1986), one_mul] at this; exact this
  have abelian_heights_eq_lem_2914 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (AbelianHeightsNs446.MatrixLinearNs1640.core_arithmetic_eq_lem_8138 Λ.L2 Λ.witt_subspace_eq_zero_of_sum_lem_4).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.prop_fld_1538.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : IsConvexMeasureLePred Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have h_step_hyp_15138 : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |IsConvexMeasureLePred Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ h_step_hyp_15138]
    linarith
  have h_eq_hyp_5006 := hM 0 1
  have h_eq_hyp_9442 := hM 1 1
  fin_cases i <;> simp only [ev, AbelianHeightsNs22.abelianHeightsDef_634, AbelianHeightsNs22.complexAnalyticDef_38, AbelianHeightsNs22.CoreArithmeticNs1466] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr polynomial_rings_eq_lem_4406
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma abs_le_of_norm_lem_2 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(hasDerivDef_8 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := card_norm_le_of_coeff_lem Λ ℓ hM hℓ i
  have e : (hasDerivDef_8 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.abelianHeightsDef_634 i)).im := by
    simp only [hasDerivDef_8]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.abelianHeightsDef_634 i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.abelianHeightsDef_634 i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.abelianHeightsDef_634 i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.abelianHeightsDef_634 i)).im
  linarith

lemma diff_eq_of_mvpoly_poly_lem_8 (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (CombinatoricsGraphNs800 Λ ℓ i) (hasDerivDef_8 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => mvpolyPolySuppDef_78 Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => hasDerivDef_8 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold hasDerivDef_8; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i (g y) (h y))) x :=
    fun i => (diff_abs_eq_zero_lem Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold mvpolyPolySuppDef_78
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma card_supp_le_of_mvpoly_poly_lem_30 (F : MvPolynomial (Fin 4) ℤ) (IsPolyCoeffNatDegLePred6 : ∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) :
    F.support.card ≤ abelianHeightsDef_396 ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (abelianHeightsDef_396 ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (IsPolyCoeffNatDegLePred6 i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma exp_le_lem_418 (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (abelianHeightsDef_396 ℓ ^ 4 : ℝ) * 2 ^ CoreArithmeticNs1994 ℓ * Real.exp (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2) ^ (4 * abelianHeightsDef_396 ℓ) ≤ MatrixLinearNs328 ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have h_le_hyp_3528 : abelianHeightsDef_396 ℓ ^ 4 ≤ 2 ^ CoreArithmeticNs1994 ℓ := by
    calc abelianHeightsDef_396 ℓ ^ 4 = ℓ ^ 56 := by unfold abelianHeightsDef_396; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ CoreArithmeticNs1994 ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold CoreArithmeticNs1994 abelianHeightsDef_396
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have h_le_hyp_414 : (abelianHeightsDef_396 ℓ ^ 4 : ℝ) ≤ 2 ^ CoreArithmeticNs1994 ℓ := by exact_mod_cast h_le_hyp_3528
  have h2 : (2 : ℝ) ^ CoreArithmeticNs1994 ℓ ≤ Real.exp (CoreArithmeticNs1994 ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2) ^ (4 * abelianHeightsDef_396 ℓ) =
      Real.exp ((4 * abelianHeightsDef_396 ℓ : ℕ) * (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, MatrixLinearNs328]
  calc (abelianHeightsDef_396 ℓ ^ 4 : ℝ) * 2 ^ CoreArithmeticNs1994 ℓ * Real.exp ((4 * abelianHeightsDef_396 ℓ : ℕ) * (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2))
      ≤ Real.exp (CoreArithmeticNs1994 ℓ) * Real.exp (CoreArithmeticNs1994 ℓ) * Real.exp ((4 * abelianHeightsDef_396 ℓ : ℕ) * (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2)) := by
        have hA : (abelianHeightsDef_396 ℓ ^ 4 : ℝ) * 2 ^ CoreArithmeticNs1994 ℓ ≤ Real.exp (CoreArithmeticNs1994 ℓ) * Real.exp (CoreArithmeticNs1994 ℓ) :=
          mul_le_mul (h_le_hyp_414.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * CoreArithmeticNs1994 ℓ + (4 * abelianHeightsDef_396 ℓ : ℕ) * (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (rho ℓ * CoreArithmeticNs1994 ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold rho A.abelianHeightsDef_498 CoreArithmeticNs1994 abelianHeightsDef_396
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end MatrixLinearNs1182

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsBlocksNs Filter Topology

theorem AbelianHeightsBlocksNs.abelian_heights_prop_lem_358 (h_step_hyp_2120 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsExpNormLePred4) (h2f : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16) (h2g : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbsLePred66) :
    AbelianHeightsNs446.MatrixLinearNs1640.A.IsMvpolyPolyDiffOnLePred := by
  intro l Λ ℓ K1 _ _ ι l1 r H F IsPolyCoeffNatDegLePred6 h_step_hyp_40776
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.prop_fld_20
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have h_step_hyp_19020 := AbelianHeightsBlocksNs.abelian_heights_le_lem_1018 h_step_hyp_2120 h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.abelianHeightsDef_498 ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (CombinatoricsGraphNs800 Λ ℓ i) (hasDerivDef_8 Λ ℓ i t s) := fun i t s ht hs =>
    diff_eq_of_abs_lem Λ ℓ i _ (by have := abs_le_of_norm_lem_2 Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (diff_eq_of_mvpoly_poly_lem_8 Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (diff_eq_of_mvpoly_poly_lem_8 Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold mvpolyPolySuppDef_78
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : hasDerivDef_8 Λ ℓ i (t + 1) s = hasDerivDef_8 Λ ℓ i t s + 1 := by simp only [hasDerivDef_8]; ring
    rw [e, pow_mul, pow_mul, abelian_heights_eq_lem_3004, abelian_heights_eq_lem_308]
  · set E := Real.exp (71 * ℓ * A.abelianHeightsDef_498 ℓ ^ 2)
    have val_fld_2826 : 1 ≤ E := Real.one_le_exp (by unfold A.abelianHeightsDef_498; positivity)
    have hb : ∀ i, ‖prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ ≤ E :=
      fun i => (h_step_hyp_19020 i).2 _ (by have := abs_le_of_norm_lem_2 Λ ℓ hM hℓ i t s hs; linarith)
    unfold mvpolyPolySuppDef_78
    refine (norm_sum_le _ _).trans ?_
    have h_abs_hyp_36 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * (abelianHeightsDef_396 ℓ - m i)) * CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ CoreArithmeticNs1994 ℓ * E ^ (4 * abelianHeightsDef_396 ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ CoreArithmeticNs1994 ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast h_step_hyp_40776 m
      have hp : ∏ i, ‖prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * (abelianHeightsDef_396 ℓ - m i)) *
          CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ abelianHeightsDef_396 ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ abelianHeightsDef_396 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (IsPolyCoeffNatDegLePred6 i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ ^ 2) ^ (abelianHeightsDef_396 ℓ - m i) * ‖CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (abelianHeightsDef_396 ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ abelianHeightsDef_396 ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (abelianHeightsDef_396 ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ CoreArithmeticNs1994 ℓ * E ^ (4 * abelianHeightsDef_396 ℓ) := Finset.sum_le_sum h_abs_hyp_36
      _ = F.support.card * (2 ^ CoreArithmeticNs1994 ℓ * E ^ (4 * abelianHeightsDef_396 ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (abelianHeightsDef_396 ℓ ^ 4 : ℕ) * (2 ^ CoreArithmeticNs1994 ℓ * E ^ (4 * abelianHeightsDef_396 ℓ)) := by
          gcongr; exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 ℓ F IsPolyCoeffNatDegLePred6
      _ ≤ MatrixLinearNs328 ℓ := by push_cast; rw [← mul_assoc]; exact exp_le_lem_418 ℓ H.prop_fld_20

end AbelianHeightsNs446.MatrixLinearNs1640
