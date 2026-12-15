module
public import Proofs.ConvexMeasure.ConvexMeasureNs900ConvexMeasure874
public import Proofs.ConvexMeasure.ConvexMeasureNs900ExpSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900.ConvexMeasureNs1410

theorem convex_measure_le_lem_3052 {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (matrix_linear_eq_lem_2406 : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406 hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem core_arithmetic_le_lem_1650 {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem convex_measure_le_lem_856 {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (h_ne_zero_hyp_608 : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg h_ne_zero_hyp_608 hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have h_step_hyp_21172 : 0 ≤ y / Θ := div_nonneg hy h_le_hyp_6660.le
  have h_step_hyp_3714 : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [h_step_hyp_3714] at hsum
  have h_le_hyp_2548 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ h_le_hyp_6660]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have core_arithmetic_exists_lem_758 : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB core_arithmetic_exists_lem_758).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have h_le_hyp_4810 : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have norm_le_lem_26 : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * norm_le_lem_26
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_4810
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem convex_measure_le_lem_3264 {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (h_step_hyp_40234 : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (h_ne_zero_hyp_1368 : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_sqrt_card_eq_hyp_2 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ h_sqrt_card_eq_hyp_2
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA h_ne_zero_hyp_1368 (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := core_arithmetic_le_lem_1650 h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have mvpoly_poly_eq_lem_1986 : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg h_le_hyp_6660 h_sqrt_card_eq_hyp_2)
  have polynomial_rings_eq_lem_4406 : Θ ≤ Θ * sM := le_mul_of_one_le_right h_le_hyp_6660 h_step_hyp_40234
  nlinarith

theorem convex_measure_le_lem_1062 {κ o N len core_arithmetic_exists_lem_182 s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_ne_zero_hyp_608 : 0 ≤ len) (hl : len ≤ 2 * Θ) (polynomial_rings_eq_lem_1442 : 0 ≤ core_arithmetic_exists_lem_182)
    (hq : 1000 * Θ * core_arithmetic_exists_lem_182 ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * core_arithmetic_exists_lem_182) :
    κ * (o + N * (100 * core_arithmetic_exists_lem_182 + r) + len * (2 * core_arithmetic_exists_lem_182)) + core_arithmetic_exists_lem_182 ≤ 2 * o + s1 := by
  have a1 : N * (100 * core_arithmetic_exists_lem_182 + r) ≤ 2 * Θ * (130 * core_arithmetic_exists_lem_182) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * core_arithmetic_exists_lem_182) ≤ 2 * Θ * (2 * core_arithmetic_exists_lem_182) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * core_arithmetic_exists_lem_182 + r) := mul_nonneg val_fld_4070 (by linarith)
  have polynomial_rings_le_lem_1128 : 0 ≤ len * (2 * core_arithmetic_exists_lem_182) := mul_nonneg h_ne_zero_hyp_608 (by linarith)
  have hB := core_arithmetic_le_lem_1650 h0 h2 (le_refl (o + N * (100 * core_arithmetic_exists_lem_182 + r) + len * (2 * core_arithmetic_exists_lem_182))) (by linarith)
  have polynomial_rings_le_lem_1056 : 1 * core_arithmetic_exists_lem_182 ≤ Θ * core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_right hΘ polynomial_rings_eq_lem_1442
  nlinarith

theorem convex_measure_le_lem_2460 {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (IsConvexMeasureExistsPred82 : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := core_arithmetic_le_lem_1650 h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem convex_measure_le_lem_2378 {U N len abs_exists_lem_148 ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (h_step_hyp_7750 : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : abs_exists_lem_148 ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (abs_exists_lem_148 + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have a1 : N * (abs_exists_lem_148 + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) val_fld_4070
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have polynomial_rings_le_lem_1128 : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ h_le_hyp_6660
  have polynomial_rings_le_lem_1056 : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg h_le_hyp_6660 h_le_hyp_6660)
  have polynomial_rings_exists_lem_148 : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_6660
  nlinarith

theorem convex_measure_le_lem_1154 {κ δ N len o s1 o₁ r h_le_hyp_1930 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_ne_zero_hyp_608 : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ h_le_hyp_1930) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_le_hyp_1930) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + h_le_hyp_1930) := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_le_hyp_1930 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_le_hyp_1930 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * h_le_hyp_1930 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg val_fld_4070 hI0
  have polynomial_rings_le_lem_1128 : 0 ≤ len * o₁ := mul_nonneg h_ne_zero_hyp_608 ho₁
  have hB := core_arithmetic_le_lem_1650 h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_le_hyp_1930) + len * o₁)) (by linarith)
  have linear_recurrence_eq_lem_372 : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have linear_recurrence_eq_lem_486 : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_372 h_le_hyp_6660
      _ = Θ ^ 6 := by ring
  have linear_recurrence_eq_lem_500 : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 ho, mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 ho₁,
    mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 hη, mul_le_mul_of_nonneg_right h_le_hyp_10286 ho₁]

theorem log_sqrt_le_lem_52 {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem convex_measure_le_lem_3146 {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (h_step_hyp_7750 : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) h_step_hyp_7750
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900.ConvexMeasureNs1410

namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_sum_lem_32 (artinGaloisDef_1328 matrixDef_284 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * artinGaloisDef_1328 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : ConvexMeasureStruct64 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : ConvexMeasureStruct82 artinGaloisDef_1328 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * convexMeasureDef_216 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) +
      L.sum * IsLogSqrtExistsPred2 artinGaloisDef_1328 sc h η (Fintype.card (Λ × Fin (m + 1))) (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) (Θ ^ 4) (convexMeasureDef_182 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      logCardSumDef_2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ artinGaloisDef_1328 * (Real.sqrt (logSqrtDef_4 (convexMeasureDef_456 sc G (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (artinGaloisDef_1328 + matrixDef_284 + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (artinGaloisDef_1328 + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, h_step_hyp_23116, h_step_hyp_17490, h_step_hyp_46892⟩ := card_le_lem_514 artinGaloisDef_1328 c₁ hc₁ c hce F
  have h_norm_le_hyp_76 : 1000000 ≤ c := by omega
  have h_step_hyp_53056 : (1000000 : ℝ) ≤ c := by exact_mod_cast h_norm_le_hyp_76
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.core_arithmetic_le_lem_686
  have h_le_hyp_4006 : (1000 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_3220 : (10 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right h_step_hyp_53056 h_log_le_hyp_614) F.val_fld_426
  have val_fld_4070 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have h_step_hyp_6686 : (L.sum : ℝ) ≤ 2 * Θ := F.exp_le_lem_612
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.witt_subspace_le_lem_564 F.exp_le_lem_612
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have prop_fld_1586 : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_hyp_4006 h_le_hyp_6660.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.prop_fld_538 2 (by omega)
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left val_fld_5822 val_fld_2864.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) := by
    refine le_trans ?_ F.prop_fld_270
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * artinGaloisDef_1328 + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.prop_fld_538 _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have val_fld_6406 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ val_fld_2864 h_step_hyp_26376
  have h_step_hyp_29202 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hθ : ((convexMeasureDef_216 Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have h_step_hyp_48100 : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold convexMeasureDef_216
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_le_hyp_6660.le _), Real.rpow_neg h_le_hyp_6660.le, h_step_hyp_48100]
  have core_arithmetic_eq_lem_2660 : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_le_hyp_6660.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (convexMeasureDef_216 Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (convexMeasureDef_216 Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [core_arithmetic_eq_lem_2660]
  have h_eq_hyp_32 : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have h_le_hyp_11280 : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_11280
  obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, prop_fld_1940⟩ := ConvexMeasureNs1410.convex_measure_le_lem_3052 (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have h_le_hyp_2760 : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans core_arithmetic_eq_lem_1694 (by linarith), schemes_curves_mem_lem_272, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.tot_deg_le_lem_36.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  ·
    have h_le_hyp_6070 : η ≤ 1 / 100 := by
      refine F.prop_fld_1322.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have h_le_hyp_6188 : (m : ℝ) ≤ Θ := by
      have h_eq_hyp_3992 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left h_eq_hyp_3992 (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.finrank_le_lem_122
    have h_step_hyp_35682 := log_sum_le_lem_54 hh F.val_fld_6058 h_le_hyp_6070 H.coreArithmeticDef_804 H.val_le_lem_24 H.tot_deg_le_lem_36 F.prop_fld_2266 H.prop_fld_590 H.submodule_le_lem_128 h_le_hyp_10286 h_le_hyp_6188
    have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ h_mem_hyp_2814))
    have h_exp_le_hyp_114 : logCardSumDef_2 h η m f e' (E + 1 / Θ) =
        logCardSumDef_2 h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold logCardSumDef_2; ring
    rw [h_exp_le_hyp_114]
    exact ConvexMeasureNs1410.convex_measure_le_lem_856 schemes_curves_mem_lem_272 h_le_hyp_2760 h_le_hyp_3220 h_step_hyp_35682.1 (h_step_hyp_35682.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg val_fld_4070 hK0) h_ne_zero_hyp_608 hP0 h_step_hyp_23116
  ·
    have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have h_step_hyp_40234 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.prop_fld_726])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul prop_fld_1538, Real.log_pow]
      push_cast
      exact ConvexMeasureNs1410.convex_measure_le_lem_3146 (Real.sqrt_nonneg _) (ConvexMeasureNs1410.log_sqrt_le_lem_52 h_le_hyp_3220) h_le_hyp_6660.le
        h_log_le_hyp_614 hℓ
    have h_ne_zero_hyp_1368 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ val_fld_5822))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 2)
    exact ConvexMeasureNs1410.convex_measure_le_lem_3264 h_le_hyp_5262 core_arithmetic_eq_lem_1694 h_le_hyp_4006 h_step_hyp_40234 H.tot_deg_le_fld h_ne_zero_hyp_1368 hA h_step_hyp_6686 hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right prop_fld_1586 (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ val_fld_2864.ne', one_mul]
    have hr : 30 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact ConvexMeasureNs1410.convex_measure_le_lem_1062 h_le_hyp_5262 core_arithmetic_eq_lem_1694 h_le_hyp_10286 H.prop_fld_1642 val_fld_4070 h_step_hyp_6686 h_ne_zero_hyp_608 hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.card_le_lem_534 ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg h_le_hyp_6660.le _)
    exact ConvexMeasureNs1410.convex_measure_le_lem_2460 h_le_hyp_5262 core_arithmetic_eq_lem_1694 (Real.rpow_nonneg h_le_hyp_6660.le _) hε h_step_hyp_17490 h_step_hyp_46892
  ·
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ := lt_of_lt_of_le (by positivity) F.artin_galois_le_lem_1336
    have h_mem_hyp_2636 : (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ : ℝ) ≤ sc.T := by
      refine le_trans F.mvpoly_poly_le_lem_180 ?_
      calc 2 * ((Θ ^ 4) ^ artinGaloisDef_1328 * Θ ^ 20) ≤ Θ * Θ ^ (4 * artinGaloisDef_1328 + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * artinGaloisDef_1328 + 21) := by ring
        _ ≤ sc.T := F.prop_fld_538 _ (by omega)
    exact ConvexMeasureNs1410.convex_measure_le_lem_2378 h_le_hyp_4006 val_fld_4070 h_step_hyp_6686 hl h_log_le_hyp_614 hℓ (Real.log_le_log core_arithmetic_exists_lem_758 h_mem_hyp_2636)
  ·
    intro δ' prop_fld_1140
    have h_le_hyp_11280 : 100 / (artin_galois_prop_lem_36 artinGaloisDef_1328 h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (val_fld_6406.trans h_step_hyp_29202))
        (by norm_num)
    exact ConvexMeasureNs1410.convex_measure_le_lem_1154 h_le_hyp_5262 core_arithmetic_eq_lem_1694 h_le_hyp_4006 prop_fld_1140 H.prop_fld_1642 val_fld_4070 h_step_hyp_6686 h_ne_zero_hyp_608 hl
      (inv_nonneg.mpr val_fld_2864.le) h_step_hyp_29202 (by positivity) h_le_hyp_11280 (Real.sqrt_nonneg η)

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
