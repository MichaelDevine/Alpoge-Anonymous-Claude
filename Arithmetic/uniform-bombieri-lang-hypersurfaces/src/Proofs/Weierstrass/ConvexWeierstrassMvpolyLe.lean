import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.Weierstrass.WeierstrassComplexNormNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A Complex

lemma complex_norm_le_lem_32 (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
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

lemma complex_norm_le_lem_97 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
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

lemma complex_eq_lem_738 (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma complex_norm_le_lem_28 (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have h_step_38512 : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := complex_eq_lem_738 (Real.pi * w.re) (Real.pi * w.im)
  rw [← h_step_38512] at hsq
  have hpi := Real.pi_pos
  have h_step_26648 : 3 < Real.pi := Real.pi_gt_three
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
  have h_step_45126 : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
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
  have aux_sym_1323 : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have aux_sym_1492 : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) h_step_45126 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma complex_norm_le_lem_14 (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := complex_norm_le_lem_28 (w - m) hr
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

lemma complex_norm_le_lem_141 (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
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
      have h1 := complex_norm_le_lem_97 ((Real.pi : ℂ) * x)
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

section AuxNs2181

variable (L : PeriodPair)

lemma aux_ne_zero_lem_928 (hL : AuxNs143 L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma aux_le_lem_2550 (hL : AuxNs143 L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma aux_lem_23000 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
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

lemma complex_norm_le_lem_21 (hL : AuxNs143 L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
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
  have hi := aux_lem_23000 a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def aux_sym_8606 (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma aux_lem_18554 (hL : AuxNs143 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : aux_sym_8606 ℓ (L.ω₂ / L.ω₁) := by
  have hi := aux_le_lem_2550 L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := complex_norm_le_lem_21 L hL a b h

lemma of_norm_lem_47 (hL : AuxNs143 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    aux_sym_8606 ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, aux_sym_6544⟩ := aux_ne_zero_lem_928 L hL
  have hi := aux_le_lem_2550 L hL
  set τ := L.ω₂ / L.ω₁ with h_step_20118
  have h_step_31128 : τ ≠ 0 := div_ne_zero aux_sym_6544 n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [h_step_20118, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr h_step_31128
  have aux_sym_8919 : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have aux_sym_6739 : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := complex_norm_le_lem_21 L hL b a h.symm
    have h_step_30769 : 0 < ‖τ‖ := norm_pos_iff.mpr h_step_31128
    rw [div_le_div_iff₀ (by linarith) h_step_30769]
    nlinarith

lemma iff_of_complex_lem_89 (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma iff_of_complex_lem_34 (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end AuxNs2181

section Blocks

variable {l : ℂ} (Λ : AuxNs420 l)

lemma norm_iff_lem_5 (i : Fin 4) :
    Λ.complexDef_473 i ≠ 0 ∧
    (∀ z, z ∈ (Λ.aux_sym_7739 i).lattice ↔ ∃ a b : ℤ, z = Λ.complexDef_473 i * (a + b * complexDef_151 Λ i)) ∧
    ‖(Λ.aux_sym_7739 i).ω₁‖ ≤ ‖Λ.complexDef_473 i‖ ∧ AuxNs143 (Λ.aux_sym_7739 i) := by
  have r1 := Λ.aux_sym_10529
  have r2 := Λ.aux_sym_3014
  obtain ⟨a1, a2⟩ := aux_ne_zero_lem_928 _ r1
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_ne_zero_lem_928 _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have aux_sym_1112 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr aux_sym_8407), one_mul] at this; exact this
  fin_cases i <;> simp only [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739, complexDef_151] <;> norm_num
  · exact ⟨a1, iff_of_complex_lem_89 _ a1, r1⟩
  · exact ⟨a2, iff_of_complex_lem_34 _ a2, m1, r1⟩
  · exact ⟨aux_sym_8407, iff_of_complex_lem_89 _ aux_sym_8407, r2⟩
  · exact ⟨aux_sym_6691, iff_of_complex_lem_34 _ aux_sym_6691, aux_sym_1112, r2⟩

lemma aux_lem_3782 (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : aux_sym_8606 ℓ (complexDef_151 Λ i) := by
  fin_cases i <;> simp only [complexDef_151] <;> norm_num
  · exact aux_lem_18554 _ Λ.aux_sym_10529 ℓ hℓ
  · exact of_norm_lem_47 _ Λ.aux_sym_10529 ℓ hℓ h1
  · exact aux_lem_18554 _ Λ.aux_sym_3014 ℓ hℓ
  · exact of_norm_lem_47 _ Λ.aux_sym_3014 ℓ hℓ h2

lemma aux_ne_zero_lem_146 (i : Fin 4) : (complexDef_151 Λ i).im ≠ 0 := by
  have := aux_lem_3782 Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : AuxNs420 l)

lemma finset_card_eq_lem_35 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma le_of_finset_lem_103 (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)) :
    |(k : ℝ) * (complexDef_151 Λ i).im| ≤ A.aux_sym_6285 ℓ + 2 := by
  have hI : 0 < |(complexDef_151 Λ i).im| := abs_pos.mpr (aux_ne_zero_lem_146 Λ i)
  have hY : 0 ≤ A.aux_sym_6285 ℓ + 2 := by unfold A.aux_sym_6285; positivity
  have hK : ((A.aux_sym_2312 Λ ℓ i : ℕ) : ℝ) ≤ (A.aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.aux_sym_2312 Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(complexDef_151 Λ i).im| ≤ (A.aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im| * |(complexDef_151 Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.aux_sym_6285 ℓ + 2 := by field_simp

lemma finset_mem_lem_14 (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (complexDef_151 Λ i).im| < A.aux_sym_6285 ℓ + 2) :
    b ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i) := by
  have hI : 0 < |(complexDef_151 Λ i).im| := abs_pos.mpr (aux_ne_zero_lem_146 Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.aux_sym_2312 Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma aux_le_lem_100 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : aux_sym_8606 ℓ (complexDef_151 Λ i)) :
    (2 * A.aux_sym_2312 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.aux_sym_6285 ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(complexDef_151 Λ i).im| := abs_pos.mpr (aux_ne_zero_lem_146 Λ i)
  have hY : 0 ≤ A.aux_sym_6285 ℓ + 2 := by unfold A.aux_sym_6285; positivity
  have hK : ((A.aux_sym_2312 Λ ℓ i : ℕ) : ℝ) ≤ (A.aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im| ≤ (A.aux_sym_6285 ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have h_step_32834 : 9 ≤ A.aux_sym_6285 ℓ := by
    unfold A.aux_sym_6285; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma eq_of_complex_lem_945 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    complexFinsetProdDef_2 Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)).card * complexFinsetProdDef_2 Λ ℓ i ζ := by
  unfold complexFinsetProdDef_2
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * complexDef_151 Λ i) = (Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma eq_of_complex_lem_1038 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    complexFinsetProdDef_2 Λ ℓ i (ζ + 1) ^ 2 = complexFinsetProdDef_2 Λ ℓ i ζ ^ 2 := by
  rw [eq_of_complex_lem_945, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma aux_mem_lem_1843 (i : Fin 4) : Λ.complexDef_473 i ∈ (Λ.aux_sym_7739 i).lattice :=
  ((norm_iff_lem_5 Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma eq_of_complex_lem_117 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : aux_sym_8053 Λ ℓ i (ζ + 1) = aux_sym_8053 Λ ℓ i ζ := by
  have aux_sym_6589 := aux_mem_lem_1843 Λ i
  have e : Λ.complexDef_473 i * (ζ + 1) = Λ.complexDef_473 i * ζ + Λ.complexDef_473 i := by ring
  have hiff : Λ.complexDef_473 i * (ζ + 1) ∈ (Λ.aux_sym_7739 i).lattice ↔ Λ.complexDef_473 i * ζ ∈ (Λ.aux_sym_7739 i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h aux_sym_6589, fun h => Submodule.add_mem _ h aux_sym_6589⟩
  unfold aux_sym_8053
  by_cases h : Λ.complexDef_473 i * ζ ∈ (Λ.aux_sym_7739 i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => complexFinsetProdDef_2 Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)).card * complexFinsetProdDef_2 Λ ℓ i z :=
      funext fun z => eq_of_complex_lem_945 Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, eq_of_complex_lem_1038]
    unfold AuxNs420.aux_decl_281
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.aux_sym_7739 i) (Λ.complexDef_473 i * ζ) ⟨_, aux_sym_6589⟩]

end Factors

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.A aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

theorem aux_lem_921 : aux_sym_8266.aux_sym_6392.A.complexDef_142 := fun l Λ ℓ i ζ =>
  ⟨eq_of_complex_lem_1038 Λ ℓ i ζ, eq_of_complex_lem_117 Λ ℓ i ζ⟩

theorem ConvexWeierstrassNs.aux_lem_31172 (h2f : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_10 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.aux_sym_464
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := aux_lem_3782 Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, aux_le_lem_100 Λ ℓ H.aux_sym_464 i hg⟩

theorem ConvexWeierstrassNs.aux_lem_25988 (h2f : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_12 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.aux_sym_464
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := aux_lem_3782 Λ ℓ (by linarith) t1 t2 i
  have hc := aux_le_lem_100 Λ ℓ H.aux_sym_464 i hg
  have h_step_17229 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i))‖ := by
    intro k _
    have h2 := complex_norm_le_lem_14 (ζ - k * complexDef_151 Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * complexDef_151 Λ i =
          2 * (1 / 2 - (n + k * complexDef_151 Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * complexDef_151 Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * complexDef_151 Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * complexDef_151 Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold complexFinsetProdDef_2
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [finset_card_eq_lem_35] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A

lemma mvpoly_complex_mem_lem_3 {l : ℂ} (Λ : AuxNs420 l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.aux_sym_18 z) (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.aux_decl_281 i (z i) ^ (m i) := by
  rw [mvpolyAlgHomComplexDef_14, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.A aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

theorem aux_lem_17923 : aux_sym_8266.aux_sym_6392.A.mvpolyComplexAevalDef_7 := by
  intro l Λ ℓ F t s aux_sym_8921 h_step_52772
  rw [mvpoly_complex_mem_lem_3, Finset.mul_sum, mvpolyComplexCoeffDef_17]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ aux_sym_8266.aux_sym_6392.aux_sym_4818 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (aux_sym_8921 i).le
  rw [aux_sym_8053, if_neg (h_step_52772 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A Filter Topology

section complexCoeffDef_6

variable {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ) (i : Fin 4)

lemma complex_deriv_lem_191 : Differentiable ℂ (complexFinsetProdDef_2 Λ ℓ i) := by
  unfold complexFinsetProdDef_2; fun_prop

lemma of_complex_lem_403 (h_step_3633 : ℂ) (h : Λ.complexDef_473 i * h_step_3633 ∈ (Λ.aux_sym_7739 i).lattice) (hI : |h_step_3633.im| < A.aux_sym_6285 ℓ + 2) :
    complexFinsetProdDef_2 Λ ℓ i h_step_3633 = 0 := by
  obtain ⟨a, b, hab⟩ := ((norm_iff_lem_5 Λ i).2.1 _).mp h
  have hz : h_step_3633 = a + b * complexDef_151 Λ i := mul_left_cancel₀ (norm_iff_lem_5 Λ i).1 hab
  have hb := finset_mem_lem_14 Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold complexFinsetProdDef_2
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * complexDef_151 Λ i - b * complexDef_151 Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma complex_eventually_lem (h_step_3633 : ℂ) : ∀ᶠ ζ in 𝓝 h_step_3633,
    Λ.complexDef_473 i * ζ ∉ ((Λ.aux_sym_7739 i).lattice : Set ℂ) \ {Λ.complexDef_473 i * h_step_3633} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.aux_sym_7739 i).compl_lattice_sdiff_singleton_mem_nhds (Λ.complexDef_473 i * h_step_3633))

lemma complex_deriv_lem_119 (h_step_3633 : ℂ) (hI : |h_step_3633.im| < A.aux_sym_6285 ℓ + 2) : DifferentiableAt ℂ (aux_sym_8053 Λ ℓ i) h_step_3633 := by
  have hϖ := (norm_iff_lem_5 Λ i).1
  by_cases h : Λ.complexDef_473 i * h_step_3633 ∈ (Λ.aux_sym_7739 i).lattice
  · have hS0 := of_complex_lem_403 Λ ℓ i h_step_3633 h hI
    have heq : aux_sym_8053 Λ ℓ i =ᶠ[𝓝 h_step_3633] fun ζ => (dslope (complexFinsetProdDef_2 Λ ℓ i) h_step_3633 ζ) ^ 2 / Λ.complexDef_473 i ^ 2 *
        ((Λ.complexDef_473 i * ζ - Λ.complexDef_473 i * h_step_3633) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.aux_sym_7739 i) (Λ.complexDef_473 i * h_step_3633) (Λ.complexDef_473 i * ζ) + 1 -
          (Λ.complexDef_473 i * ζ - Λ.complexDef_473 i * h_step_3633) ^ 2 / (Λ.complexDef_473 i * h_step_3633) ^ 2) -
        complexFinsetProdDef_2 Λ ℓ i ζ ^ 2 * (aux_sym_8266.aux_decl_67 l / 3) := by
      filter_upwards [complex_eventually_lem Λ i h_step_3633] with ζ hζ
      by_cases hz : ζ = h_step_3633
      · subst hz
        rw [aux_sym_8053, if_pos h, dslope_same, hS0]
        simp
      · have aux_sym_8036 : Λ.complexDef_473 i * ζ ≠ Λ.complexDef_473 i * h_step_3633 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.complexDef_473 i * ζ ∉ (Λ.aux_sym_7739 i).lattice := fun hm => hζ ⟨hm, aux_sym_8036⟩
        rw [aux_sym_8053, if_neg hn]
        have h_step_51808 := (Λ.aux_sym_7739 i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.complexDef_473 i * h_step_3633) h (Λ.complexDef_473 i * ζ)
        rw [if_neg aux_sym_8036] at h_step_51808
        have aux_sym_4289 := sub_smul_dslope (complexFinsetProdDef_2 Λ ℓ i) h_step_3633 ζ
        rw [hS0, sub_zero, smul_eq_mul] at aux_sym_4289
        simp only [AuxNs420.aux_decl_281]
        rw [← h_step_51808, ← aux_sym_4289]
        field_simp
    rw [heq.differentiableAt_iff]
    have h_step_17771 : DifferentiableAt ℂ (dslope (complexFinsetProdDef_2 Λ ℓ i) h_step_3633) h_step_3633 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (complex_deriv_lem_191 Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.aux_sym_7739 i) (Λ.complexDef_473 i * h_step_3633))
        (Λ.complexDef_473 i * h_step_3633) := ((Λ.aux_sym_7739 i).analyticAt_weierstrassPExcept _).differentiableAt
    have aux_sym_8385 : DifferentiableAt ℂ (fun ζ : ℂ => Λ.complexDef_473 i * ζ) h_step_3633 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.aux_sym_7739 i) (Λ.complexDef_473 i * h_step_3633) (Λ.complexDef_473 i * ζ)) h_step_3633 :=
      hP.comp h_step_3633 aux_sym_8385
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.complexDef_473 i * ζ - Λ.complexDef_473 i * h_step_3633) ^ 2) h_step_3633 :=
      (aux_sym_8385.sub_const _).pow 2
    exact (((h_step_17771.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((complex_deriv_lem_191 Λ ℓ i h_step_3633).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 h_step_3633, Λ.complexDef_473 i * ζ ∉ ((Λ.aux_sym_7739 i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.aux_sym_7739 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : aux_sym_8053 Λ ℓ i =ᶠ[𝓝 h_step_3633] fun ζ => complexFinsetProdDef_2 Λ ℓ i ζ ^ 2 * Λ.aux_decl_281 i (Λ.complexDef_473 i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold aux_sym_8053; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.aux_sym_7739 i)) (Λ.complexDef_473 i * h_step_3633) :=
      (Λ.aux_sym_7739 i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.aux_sym_7739 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [AuxNs420.aux_decl_281]
    exact ((complex_deriv_lem_191 Λ ℓ i h_step_3633).pow 2).mul
      ((hP.comp h_step_3633 (differentiableAt_id.const_mul _)).sub_const _)

end complexCoeffDef_6

lemma norm_le_of_complex_lem_178 {l : ℂ} (Λ : AuxNs420 l) : ‖aux_sym_8266.aux_decl_67 l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (aux_sym_8266.aux_decl_67 l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.aux_sym_10249
    have hf : aux_sym_8266.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [aux_sym_8266.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [aux_sym_1134] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have h_step_30850 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := aux_sym_8266.aux_sym_6392.aux_lem_21158 Λ.L1 Λ.aux_sym_10529
  have aux_sym_2099 := (aux_sym_8266.aux_sym_6392.aux_lem_10508 Λ.L1 Λ.aux_sym_10529).2
  have aux_sym_2202 : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (aux_ne_zero_lem_928 _ Λ.aux_sym_10529).1) (aux_sym_2099 w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have aux_sym_4074 : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) aux_sym_2202 aux_sym_4074
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum aux_sym_2202 hs1 aux_sym_4074
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : aux_sym_8266.aux_decl_67 l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have h_step_35230 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : aux_sym_8266.aux_decl_67 l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ) (i : Fin 4)

lemma complex_norm_eq_lem_22 (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma aux_le_lem_7735 (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2)) := by
  refine (complex_norm_le_lem_32 _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i)).im = Real.pi * (ζ.im - k * (complexDef_151 Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := le_of_finset_lem_103 Λ ℓ i k hk
  have := abs_sub ζ.im (k * (complexDef_151 Λ i).im)
  nlinarith [Real.pi_pos]

lemma norm_exp_le_of_complex_lem_43 (ζ : ℂ) :
    ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))) := by
  unfold complexFinsetProdDef_2
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => aux_le_lem_7735 Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, finset_card_eq_lem_35, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma norm_exp_le_of_complex_lem_51 (ζ h_step_3633 : ℂ) (h0 : Λ.complexDef_473 i * h_step_3633 ∈ (Λ.aux_sym_7739 i).lattice)
    (hI0 : |h_step_3633.im| < A.aux_sym_6285 ℓ + 2) (hd : ‖ζ - h_step_3633‖ ≤ 1 / 2) :
    ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ≤
      30 * ‖ζ - h_step_3633‖ * Real.exp ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((norm_iff_lem_5 Λ i).2.1 _).mp h0
  have hz : h_step_3633 = a + b * complexDef_151 Λ i := mul_left_cancel₀ (norm_iff_lem_5 Λ i).1 hab
  have hb := finset_mem_lem_14 Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.aux_sym_6285; positivity)
  unfold complexFinsetProdDef_2
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * complexDef_151 Λ i))‖ ≤ 30 * ‖ζ - h_step_3633‖ := by
    have e : ζ - b * complexDef_151 Λ i = (ζ - h_step_3633) + a := by rw [hz]; ring
    rw [e, complex_norm_eq_lem_22]
    refine (complex_norm_le_lem_141 _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have aux_sym_5187 : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - h_step_3633)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * complexDef_151 Λ i))‖ ≤
        Real.exp ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.aux_sym_2312 Λ ℓ i : ℤ)) (A.aux_sym_2312 Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => aux_le_lem_7735 Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.aux_sym_2312 Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, finset_card_eq_lem_35]; rfl
      _ ≤ B ^ (2 * A.aux_sym_2312 Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - h_step_3633‖ * Real.exp ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma norm_exp_le_of_complex_lem_23 (ζ : ℂ) (hI : |ζ.im| ≤ A.aux_sym_6285 ℓ + 3 / 2) (hn : Λ.complexDef_473 i * ζ ∉ (Λ.aux_sym_7739 i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.aux_sym_7739 i).ω₂ / (Λ.aux_sym_7739 i).ω₁‖ ≤ ℓ) :
    ‖aux_sym_8053 Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2)))) *
      (900 * ‖(Λ.aux_sym_7739 i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.aux_sym_7739 i).ω₁‖⁻¹ ^ 2 +
        ‖aux_sym_8266.aux_decl_67 l‖ / 3) := by
  obtain ⟨hϖ, h_step_6662, h_step_44170, h_step_23599⟩ := norm_iff_lem_5 Λ i
  set L := Λ.aux_sym_7739 i with hL
  set ϖ := Λ.complexDef_473 i with h_step_1453
  set P := (2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2)) with h_step_45036
  set W := ‖L.ω₁‖⁻¹ with hW
  have h_step_39489 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_928 L h_step_23599).1
  have h_step_30850 : 0 ≤ W := by positivity
  have h_step_7344 : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ h_step_39489 h_step_44170
  have h_step_43901 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, h_step_33282⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with h_step_4499
  have h_step_18726 : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have h_step_42453 : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [h_step_33282, dist_eq_norm, dist_eq_norm] at h1
    rw [h_step_4499, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := aux_sym_8266.aux_sym_6392.aux_lem_22551 L h_step_23599 z h_step_18726 h_step_42453
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [h_step_4499]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.aux_decl_281 i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖aux_sym_8266.aux_decl_67 l‖ / 3) := by
    unfold AuxNs420.aux_decl_281
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - aux_sym_8266.aux_decl_67 l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖aux_sym_8266.aux_decl_67 l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have aux_sym_9222 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have aux_sym_8421 : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := norm_exp_le_of_complex_lem_43 Λ ℓ i ζ
  rw [← h_step_45036] at hS
  have hS2 : ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have h_step_40194 : ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr h_step_18726) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖complexFinsetProdDef_2 Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set h_step_3633 := y / ϖ with aux_sym_4691
      have hy0 : ϖ * h_step_3633 = y := by rw [aux_sym_4691]; field_simp
      have hd : ‖ζ - h_step_3633‖ = ‖z‖ / ‖ϖ‖ := by
        rw [h_step_4499, ← hy0, ← mul_sub, norm_mul]; field_simp
      have aux_sym_5488 : ‖ζ - h_step_3633‖ < 1 / 2 := by rw [hd, div_lt_iff₀ h_step_43901]; linarith
      have hI0 : |h_step_3633.im| < A.aux_sym_6285 ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - h_step_3633)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub h_step_3633.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have h_step_45561 := norm_exp_le_of_complex_lem_51 Λ ℓ i ζ h_step_3633 (by rw [hy0]; exact hy) hI0 aux_sym_5488.le
      rw [← h_step_45036] at h_step_45561
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - h_step_3633‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - h_step_3633‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr h_step_18726) h_step_43901
      have : ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - h_step_3633‖⁻¹ = ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ * ‖ζ - h_step_3633‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - h_step_3633‖ * Real.exp P = 30 * Real.exp P * ‖ζ - h_step_3633‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold aux_sym_8053
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 * ‖Λ.aux_decl_281 i (ϖ * ζ)‖
      ≤ ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖aux_sym_8266.aux_decl_67 l‖ / 3)) := by gcongr
    _ = ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖aux_sym_8266.aux_decl_67 l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖aux_sym_8266.aux_decl_67 l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A Filter Topology

lemma aux_le_lem_4847 (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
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

lemma exp_le_lem_244 (ℓ W aux_sym_4170 A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (aux_sym_6200 : 0 ≤ aux_sym_4170) (h_step_32142 : aux_sym_4170 ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * aux_sym_4170 ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have h_step_8187 : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have aux_sym_4620 : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have h_step_35230 : aux_sym_4170 ^ 4 ≤ Q := by
    calc aux_sym_4170 ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ aux_sym_6200 h_step_32142 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have aux_sym_7560 : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have h_step_15476 : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have aux_sym_5044 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.A aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs Filter Topology

theorem ConvexWeierstrassNs.aux_lem_28591 (h_step_1831 : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_11) (h2f : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_16 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.aux_sym_464
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h_step_1831 l Λ ℓ K1 ι l1 r H
  have hg := aux_lem_3782 Λ ℓ (by linarith) t1 t2 i
  have hc := aux_le_lem_100 Λ ℓ H.aux_sym_464 i hg
  have h_step_47604 : ‖(Λ.aux_sym_7739 i).ω₂ / (Λ.aux_sym_7739 i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [AuxNs420.aux_sym_7739] using t1 | simpa [AuxNs420.aux_sym_7739] using t2
  have h_step_39649 : ‖(Λ.aux_sym_7739 i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [AuxNs420.aux_sym_7739] using e1 | simpa [AuxNs420.aux_sym_7739] using e2
  have hY : 100 ≤ A.aux_sym_6285 ℓ := by
    unfold A.aux_sym_6285; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := exp_le_lem_244 ℓ _ _ _ hl (by positivity) h_step_39649 (by positivity) e1 (norm_le_of_complex_lem_178 Λ)
  have hϖ := (norm_iff_lem_5 Λ i).1
  refine ⟨fun ζ hζ => (complex_deriv_lem_119 Λ ℓ i ζ (by have : |ζ.im| ≤ A.aux_sym_6285 ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := norm_exp_le_of_complex_lem_43 Λ ℓ i ζ
    have hN := aux_le_lem_4847 ℓ (A.aux_sym_6285 ℓ) (A.aux_sym_2312 Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖complexFinsetProdDef_2 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.aux_sym_6285 ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (complex_deriv_lem_119 Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖aux_sym_8053 Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖aux_sym_8053 Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.complexDef_473 i * z ∉ ((Λ.aux_sym_7739 i).lattice : Set ℂ) \ {Λ.complexDef_473 i * ζ} :=
      nhdsWithin_le_nhds (complex_eventually_lem Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.aux_sym_6285 ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.aux_sym_6285 ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z aux_sym_8036 hnl aux_sym_6739
    have hn : Λ.complexDef_473 i * z ∉ (Λ.aux_sym_7739 i).lattice :=
      fun hm => hnl ⟨hm, fun he => aux_sym_8036 (mul_left_cancel₀ hϖ he)⟩
    have hb := norm_exp_le_of_complex_lem_23 Λ ℓ i z aux_sym_6739.le hn (by linarith) h_step_47604
    have hN := aux_le_lem_4847 ℓ (A.aux_sym_6285 ℓ) (A.aux_sym_2312 Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) aux_sym_6739.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.aux_sym_6285 ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.aux_sym_2312 Λ ℓ i + 1) * (Real.pi * (|z.im| + A.aux_sym_6285 ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A Filter Topology

section AuxNs3026

variable {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ)

lemma aux_sym_8785 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.complexDef_473 i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := aux_ne_zero_lem_928 _ Λ.aux_sym_10529
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_ne_zero_lem_928 _ Λ.aux_sym_3014
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.aux_sym_10529.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have aux_sym_1112 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.aux_sym_3014.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr aux_sym_8407), one_mul] at this; exact this
  have aux_sym_9946 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (aux_sym_8266.aux_sym_6392.aux_lem_10508 Λ.L2 Λ.aux_sym_3014).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.aux_sym_7333.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : aux_sym_36 Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have h_step_13365 : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |aux_sym_36 Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ h_step_13365]
    linarith
  have h_step_28959 := hM 0 1
  have h_step_53895 := hM 1 1
  fin_cases i <;> simp only [ev, AuxNs420.complexDef_473, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr aux_sym_6691
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma le_of_complex_norm_lem_5 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(aux_sym_9820 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := aux_sym_8785 Λ ℓ hM hℓ i
  have e : (aux_sym_9820 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.complexDef_473 i)).im := by
    simp only [aux_sym_9820]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.complexDef_473 i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.complexDef_473 i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.complexDef_473 i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.complexDef_473 i)).im
  linarith

lemma complex_deriv_of_mvpoly_lem_7 (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (aux_sym_8053 Λ ℓ i) (aux_sym_9820 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => mvpolyComplexCoeffDef_17 Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => aux_sym_9820 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold aux_sym_9820; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i (g y) (h y))) x :=
    fun i => (complex_deriv_lem_191 Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold mvpolyComplexCoeffDef_17
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma aux_le_lem_8643 (F : MvPolynomial (Fin 4) ℤ) (aux_sym_8921 : ∀ i, F.degreeOf i < aux_sym_4818 ℓ) :
    F.support.card ≤ aux_sym_4818 ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (aux_sym_4818 ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (aux_sym_8921 i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma exp_le_lem_215 (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (aux_sym_4818 ℓ ^ 4 : ℝ) * 2 ^ aux_sym_5232 ℓ * Real.exp (71 * ℓ * A.aux_sym_6285 ℓ ^ 2) ^ (4 * aux_sym_4818 ℓ) ≤ aux_sym_1090 ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have h_step_12838 : aux_sym_4818 ℓ ^ 4 ≤ 2 ^ aux_sym_5232 ℓ := by
    calc aux_sym_4818 ℓ ^ 4 = ℓ ^ 56 := by unfold aux_sym_4818; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ aux_sym_5232 ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold aux_sym_5232 aux_sym_4818
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have h_step_1409 : (aux_sym_4818 ℓ ^ 4 : ℝ) ≤ 2 ^ aux_sym_5232 ℓ := by exact_mod_cast h_step_12838
  have h2 : (2 : ℝ) ^ aux_sym_5232 ℓ ≤ Real.exp (aux_sym_5232 ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.aux_sym_6285 ℓ ^ 2) ^ (4 * aux_sym_4818 ℓ) =
      Real.exp ((4 * aux_sym_4818 ℓ : ℕ) * (71 * ℓ * A.aux_sym_6285 ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, aux_sym_1090]
  calc (aux_sym_4818 ℓ ^ 4 : ℝ) * 2 ^ aux_sym_5232 ℓ * Real.exp ((4 * aux_sym_4818 ℓ : ℕ) * (71 * ℓ * A.aux_sym_6285 ℓ ^ 2))
      ≤ Real.exp (aux_sym_5232 ℓ) * Real.exp (aux_sym_5232 ℓ) * Real.exp ((4 * aux_sym_4818 ℓ : ℕ) * (71 * ℓ * A.aux_sym_6285 ℓ ^ 2)) := by
        have hA : (aux_sym_4818 ℓ ^ 4 : ℝ) * 2 ^ aux_sym_5232 ℓ ≤ Real.exp (aux_sym_5232 ℓ) * Real.exp (aux_sym_5232 ℓ) :=
          mul_le_mul (h_step_1409.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * aux_sym_5232 ℓ + (4 * aux_sym_4818 ℓ : ℕ) * (71 * ℓ * A.aux_sym_6285 ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (aux_sym_7793 ℓ * aux_sym_5232 ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold aux_sym_7793 A.aux_sym_6285 aux_sym_5232 aux_sym_4818
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end AuxNs3026

end aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.A aux_sym_8266.aux_sym_6392.ConvexWeierstrassNs Filter Topology

theorem ConvexWeierstrassNs.aux_lem_15409 (h_step_1831 : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_11) (h2f : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5) (h2g : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_7) :
    aux_sym_8266.aux_sym_6392.A.numberFieldMvpolyRingHomDef_7 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F aux_sym_8921 h_step_36023
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.aux_sym_464
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have h_step_16821 := ConvexWeierstrassNs.aux_lem_28591 h_step_1831 h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.aux_sym_6285 ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (aux_sym_8053 Λ ℓ i) (aux_sym_9820 Λ ℓ i t s) := fun i t s ht hs =>
    complex_deriv_lem_119 Λ ℓ i _ (by have := le_of_complex_norm_lem_5 Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (complex_deriv_of_mvpoly_lem_7 Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (complex_deriv_of_mvpoly_lem_7 Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold mvpolyComplexCoeffDef_17
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : aux_sym_9820 Λ ℓ i (t + 1) s = aux_sym_9820 Λ ℓ i t s + 1 := by simp only [aux_sym_9820]; ring
    rw [e, pow_mul, pow_mul, eq_of_complex_lem_1038, eq_of_complex_lem_117]
  · set E := Real.exp (71 * ℓ * A.aux_sym_6285 ℓ ^ 2)
    have aux_sym_4735 : 1 ≤ E := Real.one_le_exp (by unfold A.aux_sym_6285; positivity)
    have hb : ∀ i, ‖complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ ≤ E :=
      fun i => (h_step_16821 i).2 _ (by have := le_of_complex_norm_lem_5 Λ ℓ hM hℓ i t s hs; linarith)
    unfold mvpolyComplexCoeffDef_17
    refine (norm_sum_le _ _).trans ?_
    have h_step_12338 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * (aux_sym_4818 ℓ - m i)) * aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ aux_sym_5232 ℓ * E ^ (4 * aux_sym_4818 ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ aux_sym_5232 ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast h_step_36023 m
      have hp : ∏ i, ‖complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * (aux_sym_4818 ℓ - m i)) *
          aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ aux_sym_4818 ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ aux_sym_4818 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (aux_sym_8921 i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ ^ 2) ^ (aux_sym_4818 ℓ - m i) * ‖aux_sym_8053 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (aux_sym_4818 ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ aux_sym_4818 ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (aux_sym_4818 ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ aux_sym_5232 ℓ * E ^ (4 * aux_sym_4818 ℓ) := Finset.sum_le_sum h_step_12338
      _ = F.support.card * (2 ^ aux_sym_5232 ℓ * E ^ (4 * aux_sym_4818 ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (aux_sym_4818 ℓ ^ 4 : ℕ) * (2 ^ aux_sym_5232 ℓ * E ^ (4 * aux_sym_4818 ℓ)) := by
          gcongr; exact_mod_cast aux_le_lem_8643 ℓ F aux_sym_8921
      _ ≤ aux_sym_1090 ℓ := by push_cast; rw [← mul_assoc]; exact exp_le_lem_215 ℓ H.aux_sym_464

end aux_sym_8266.aux_sym_6392
