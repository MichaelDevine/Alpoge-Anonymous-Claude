module

public import Proofs.Measure.MeasureGaloisNumberField201

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs601.GaloisNumberFieldNs21

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4121 {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (h_step_6298 : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at h_step_6298
      simp at h_step_6298
      linarith
    · exact_mod_cast h
  have h_step_30653 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [h_step_6298]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have h_step_2030 : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left h_step_30653 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have h_step_54329 : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) h_step_30653
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h_step_2030)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem log_le_lem_314 (E : AuxNs3964 L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.expDef_32 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.fld_1473; positivity) E.g.fld_2681
  rw [le_div_iff₀ hN]
  unfold AuxNs3964.expDef_32 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem aux_sym_1894 {x e q₀ : ℝ} (hx : 1 ≤ x) (aux_sym_1386 : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem aux_le_lem_9092 {iN cN Sf Pm d J sF L₀ Λ F X s aux_sym_8996 aux_sym_2031 aux_sym_2818 aux_sym_4884 B : ℝ} (aux_sym_11024 : 0 ≤ iN) (h_step_7475 : 0 < cN)
    (h_step_24276 : Sf ≤ d * J * sF) (aux_sym_5952 : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ aux_sym_4884) (hd : 0 ≤ d) (h_step_24858 : 0 ≤ L₀)
    (h_step_39855 : L₀ ≤ Λ) (h_step_27719 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (h_step_1237 : Pm = F * s * aux_sym_8996) (hs0 : 0 ≤ s)
    (hs : s ≤ aux_sym_2818) (h_step_39591 : 0 ≤ aux_sym_8996) (h_step_12366 : aux_sym_8996 ≤ aux_sym_2031) (hfin : X ^ 2 * aux_sym_2031 * d * Λ * aux_sym_4884 ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ aux_sym_2818 * B := by
  have hF0 : 0 ≤ F := h_step_27719.trans hsF
  have h_step_54353 : 0 ≤ X := hF0.trans hF
  have h_step_27993 : 0 ≤ aux_sym_2818 := hs0.trans hs
  have h_step_10967 : 0 ≤ aux_sym_2031 := h_step_39591.trans h_step_12366
  have h_step_17208 : 0 ≤ aux_sym_4884 := le_trans (mul_nonneg aux_sym_11024 (inv_nonneg.2 h_step_7475.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [h_step_1237]; exact mul_nonneg (mul_nonneg hF0 hs0) h_step_39591
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_24276 (mul_nonneg h_step_7475.le hP0)) aux_sym_11024
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [aux_sym_5952]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * aux_sym_2818 * aux_sym_2031 := by
    rw [h_step_1237]
    have h4 : F * s * aux_sym_8996 ≤ F * aux_sym_2818 * aux_sym_2031 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) h_step_12366 h_step_39591 (mul_nonneg hF0 h_step_27993)
    have h5 : sF * (F * s * aux_sym_8996) ≤ F * (F * aux_sym_2818 * aux_sym_2031) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) h_step_39591) hF0
    have aux_sym_10106 : F * (F * aux_sym_2818 * aux_sym_2031) ≤ X * (X * aux_sym_2818 * aux_sym_2031) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF h_step_27993) h_step_10967)
        (mul_nonneg (mul_nonneg hF0 h_step_27993) h_step_10967) h_step_54353
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ aux_sym_4884 * (d * Λ * (X ^ 2 * aux_sym_2818 * aux_sym_2031)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left h_step_39855 hd) h3 (mul_nonneg h_step_27719 hP0)
      (mul_nonneg hd (h_step_24858.trans h_step_39855))) (mul_nonneg (mul_nonneg hd h_step_24858) (mul_nonneg h_step_27719 hP0)) h_step_17208
  have h_step_21241 : aux_sym_4884 * (d * Λ * (X ^ 2 * aux_sym_2818 * aux_sym_2031)) = aux_sym_2818 * (X ^ 2 * aux_sym_2031 * d * Λ * aux_sym_4884) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ aux_sym_2818 * (X ^ 2 * aux_sym_2031 * d * Λ * aux_sym_4884) := h7.trans h_step_21241.le
    _ ≤ aux_sym_2818 * B := mul_le_mul_of_nonneg_left hfin h_step_27993

theorem aux_le_lem_4200 {iN aux_sym_2016 d aux_sym_7328 T Z y Pm F X s aux_sym_8996 aux_sym_2031 aux_sym_2818 B : ℝ} (h_step_43196 : 0 ≤ iN) (aux_sym_11024 : iN ≤ 1) (h_step_10858 : 0 ≤ aux_sym_2016)
    (h_step_51065 : aux_sym_2016 ≤ Z) (hd : 0 ≤ d) (h_step_52662 : 0 ≤ aux_sym_7328) (h_step_19372 : aux_sym_7328 ≤ Z) (aux_sym_1266 : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (h_step_1237 : Pm = F * s * aux_sym_8996) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ aux_sym_2818) (h_step_39591 : 0 ≤ aux_sym_8996)
    (h_step_12366 : aux_sym_8996 ≤ aux_sym_2031) (hfin : X * aux_sym_2031 * d * y ≤ B) :
    iN * (aux_sym_2016 * (d * (aux_sym_7328 * (T⁻¹ * Pm)))) ≤ aux_sym_2818 * B := by
  have h_step_1054 : 0 < Z := by linarith
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_step_27993 : 0 ≤ aux_sym_2818 := hs0.trans hs
  have h_step_10967 : 0 ≤ aux_sym_2031 := h_step_39591.trans h_step_12366
  have hP0 : 0 ≤ Pm := by rw [h_step_1237]; exact mul_nonneg (mul_nonneg hF0 hs0) h_step_39591
  have h_step_1237 : Pm ≤ X * aux_sym_2818 * aux_sym_2031 := by
    rw [h_step_1237]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) h_step_12366 h_step_39591 (mul_nonneg (hF0.trans hF) h_step_27993)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_4786, inv_mul_eq_div, le_div_iff₀ h_step_1054]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 h_step_1054.le) hy
  have h_step_19614 : 0 ≤ T⁻¹ := inv_nonneg.2 aux_sym_4786.le
  have h1 : iN * (aux_sym_2016 * (d * (aux_sym_7328 * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul aux_sym_11024 (mul_le_mul h_step_51065 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_19372
      (mul_nonneg h_step_19614 hP0)) hd) (mul_nonneg hd (mul_nonneg h_step_52662 (mul_nonneg h_step_19614 hP0))) h_step_1054.le)
      (mul_nonneg h_step_10858 (mul_nonneg hd (mul_nonneg h_step_52662 (mul_nonneg h_step_19614 hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * aux_sym_2818 * aux_sym_2031)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left h_step_1237 hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * aux_sym_2818 * aux_sym_2031)) = aux_sym_2818 * (X * aux_sym_2031 * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ aux_sym_2818 * B := mul_le_mul_of_nonneg_left hfin h_step_27993

end aux_sym_10207.AuxNs601.GaloisNumberFieldNs21

end
