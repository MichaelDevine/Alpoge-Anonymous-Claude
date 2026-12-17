module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma eq_of_power_series_lem_9 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma eq_of_power_series_lem_17 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma of_weierstrass_power_series_lem_7 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : weierstrassPowerSeriesDef_6 W P) : weierstrassPowerSeriesDef_6 (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [eq_of_power_series_lem_9, h1], by simp [eq_of_power_series_lem_9, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma eq_of_weierstrass_power_series_lem_7 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (weierstrassPowerSeriesDef_11 W P) = weierstrassPowerSeriesDef_11 (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [weierstrassPowerSeriesDef_11, map_C, h2, h3]

private lemma of_weierstrass_power_series_lem_11 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : weierstrassPowerSeriesDef_4 W P φ) : weierstrassPowerSeriesDef_4 (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [eq_of_power_series_lem_9, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← eq_of_power_series_lem_17, ← eq_of_power_series_lem_17, eq_of_weierstrass_power_series_lem_7] at this
  exact this

end Map

private lemma complex_eq_of_power_series_lem (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma complex_norm_le_lem_108 {a : ℕ → ℤ} (ha : cardDef_11 a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h_step_54948 : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard h_step_54948 (Real.sqrt_nonneg _) hn'.le

private lemma power_series_complex_lem_7 {a : ℕ → ℤ} (ha : cardDef_11 a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (complexSumDef_70 a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (complex_norm_le_lem_108 ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, complexSumDef_70]
  exact hs.hasSum

theorem aux_lem_32268 : auxDef_13758 := by
  intro h_step_19244 h_step_56114 h_step_11180 h_step_4223 h_step_3556 h_step_38945 W L a h_step_23330 hL ha
  have h_step_1004 : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, h_step_21846⟩ := h_step_19244 W _ h_step_1004 (h_step_56114 W a ha)
  have hPc := of_weierstrass_power_series_lem_7 (Int.castRingHom ℂ) W hP
  have h_step_34224 := of_weierstrass_power_series_lem_11 (Rat.castHom ℂ) _ h_step_21846
  rw [WeierstrassCurve.map_map, complex_eq_of_power_series_lem, complex_eq_of_power_series_lem,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at h_step_34224
  obtain ⟨Q, hQ, h_step_42729, h_step_40760⟩ :=
    h_step_11180 _ L hL _ (complexSumDef_70 a) h_step_34224.1 (power_series_complex_lem_7 (h_step_38945 W a ha))
  have h_step_35581 := ((h_step_4223 ℂ _).2 Q _ _ _ hQ hPc h_step_42729 h_step_34224)
  have h_step_8187 : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((h_step_35581 (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : weierstrassPowerSeriesDef_6 (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← h_step_8187]
    exact hQ
  have h_step_21208 : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (h_step_3556 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [h_step_40760] with q hq
  rw [h_step_21208] at hq
  simpa [coeff_map] using hq

end AuxNs3019
