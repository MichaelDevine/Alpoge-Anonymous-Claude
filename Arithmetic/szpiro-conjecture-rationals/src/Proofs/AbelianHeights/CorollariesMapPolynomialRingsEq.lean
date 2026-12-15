module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma polynomial_rings_eq_lem_2476 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma deriv_eq_lem_596 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma abelian_heights_prop_lem_286 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : IsAbelianHeightsEqZeroPred10 W P) : IsAbelianHeightsEqZeroPred10 (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [polynomial_rings_eq_lem_2476, h1], by simp [polynomial_rings_eq_lem_2476, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma abelian_heights_eq_lem_2898 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (abelianHeightsDef_640 W P) = abelianHeightsDef_640 (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [abelianHeightsDef_640, map_C, h2, h3]

private lemma abelian_heights_prop_lem_566 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : IsDerivEqZeroPred4 W P φ) : IsDerivEqZeroPred4 (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [polynomial_rings_eq_lem_2476, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← deriv_eq_lem_596, ← deriv_eq_lem_596, abelian_heights_eq_lem_2898] at this
  exact this

end Map

private lemma abelian_heights_eq_lem_1966 (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma norm_le_lem_806 {a : ℕ → ℤ} (ha : IsCardAbsLePred a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h_le_hyp_15132 : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard h_le_hyp_15132 (Real.sqrt_nonneg _) hn'.le

private lemma has_sum_coeff_eventually_lem {a : ℕ → ℤ} (ha : IsCardAbsLePred a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (sumDef_622 a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (norm_le_lem_806 ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, sumDef_622]
  exact hs.hasSum

theorem abelian_heights_eq_zero_lem_238 : IsAbelianHeightsEqPred1154 := by
  intro h_step_hyp_21746 h_mem_hyp_4378 h_step_hyp_12656 h_eq_hyp_688 h_step_hyp_4038 h_step_hyp_44092 W L a h_step_hyp_26378 hL ha
  have h_ne_zero_hyp_34 : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, h_log_hyp_206⟩ := h_step_hyp_21746 W _ h_ne_zero_hyp_34 (h_mem_hyp_4378 W a ha)
  have hPc := abelian_heights_prop_lem_286 (Int.castRingHom ℂ) W hP
  have h_eq_hyp_5954 := abelian_heights_prop_lem_566 (Rat.castHom ℂ) _ h_log_hyp_206
  rw [WeierstrassCurve.map_map, abelian_heights_eq_lem_1966, abelian_heights_eq_lem_1966,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at h_eq_hyp_5954
  obtain ⟨Q, hQ, h_log_le_hyp_894, h_step_hyp_46174⟩ :=
    h_step_hyp_12656 _ L hL _ (sumDef_622 a) h_eq_hyp_5954.1 (has_sum_coeff_eventually_lem (h_step_hyp_44092 W a ha))
  have h_eq_hyp_6180 := ((h_eq_hyp_688 ℂ _).2 Q _ _ _ hQ hPc h_log_le_hyp_894 h_eq_hyp_5954)
  have h_step_hyp_9322 : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((h_eq_hyp_6180 (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : IsAbelianHeightsEqZeroPred10 (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← h_step_hyp_9322]
    exact hQ
  have h_le_hyp_5894 : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (h_step_hyp_4038 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [h_step_hyp_46174] with q hq
  rw [h_le_hyp_5894] at hq
  simpa [coeff_map] using hq

end Corollaries
