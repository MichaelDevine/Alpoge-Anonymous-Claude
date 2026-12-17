module
public import Proofs.Measure.MeasureLogSqrtLe5
public import Proofs.Measure.MeasureExpLogEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs5455.AuxNs2853.MeasureLogNs8

theorem aux_le_lem_7421 {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (aux_sym_2090 : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left aux_sym_2090 hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem aux_le_lem_2402 {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem aux_le_lem_2045 {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (h_step_17229 : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have h_step_23845 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg h_step_17229 hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have h_step_18726 : 0 ≤ y / Θ := div_nonneg hy h_step_23845.le
  have h_step_3268 : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [h_step_3268] at hsum
  have h_step_9333 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ h_step_23845]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have aux_sym_6142 : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB aux_sym_6142).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have h_step_17377 : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have aux_sym_4595 : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have aux_sym_514 : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * aux_sym_514
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) h_step_17377
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem aux_le_lem_8042 {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (h_step_35520 : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (h_step_37854 : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_35554 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ h_step_35554
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA h_step_37854 (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := aux_le_lem_2402 h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have aux_sym_8407 : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg h_step_23845 h_step_35554)
  have aux_sym_6691 : Θ ≤ Θ * sM := le_mul_of_one_le_right h_step_23845 h_step_35520
  nlinarith

theorem aux_le_lem_2520 {κ o N len aux_sym_1492 s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_step_17229 : 0 ≤ len) (hl : len ≤ 2 * Θ) (aux_sym_2439 : 0 ≤ aux_sym_1492)
    (hq : 1000 * Θ * aux_sym_1492 ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * aux_sym_1492) :
    κ * (o + N * (100 * aux_sym_1492 + r) + len * (2 * aux_sym_1492)) + aux_sym_1492 ≤ 2 * o + s1 := by
  have a1 : N * (100 * aux_sym_1492 + r) ≤ 2 * Θ * (130 * aux_sym_1492) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * aux_sym_1492) ≤ 2 * Θ * (2 * aux_sym_1492) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * aux_sym_1492 + r) := mul_nonneg aux_sym_6804 (by linarith)
  have aux_sym_6438 : 0 ≤ len * (2 * aux_sym_1492) := mul_nonneg h_step_17229 (by linarith)
  have hB := aux_le_lem_2402 h0 h2 (le_refl (o + N * (100 * aux_sym_1492 + r) + len * (2 * aux_sym_1492))) (by linarith)
  have aux_sym_6135 : 1 * aux_sym_1492 ≤ Θ * aux_sym_1492 := mul_le_mul_of_nonneg_right hΘ aux_sym_2439
  nlinarith

theorem aux_le_lem_6149 {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (aux_sym_5944 : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := aux_le_lem_2402 h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem aux_le_lem_5884 {U N len aux_sym_3262 ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (h_step_6812 : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : aux_sym_3262 ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (aux_sym_3262 + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have a1 : N * (aux_sym_3262 + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6804
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have aux_sym_6438 : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ h_step_23845
  have aux_sym_6135 : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg h_step_23845 h_step_23845)
  have aux_sym_1912 : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) h_step_23845
  nlinarith

theorem aux_le_lem_2802 {κ δ N len o s1 o₁ r h_step_7138 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_step_17229 : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ h_step_7138) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_step_7138) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + h_step_7138) := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_step_7138 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_step_7138 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * h_step_7138 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg aux_sym_6804 hI0
  have aux_sym_6438 : 0 ≤ len * o₁ := mul_nonneg h_step_17229 ho₁
  have hB := aux_le_lem_2402 h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_step_7138) + len * o₁)) (by linarith)
  have aux_sym_4183 : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have aux_sym_5336 : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right aux_sym_4183 h_step_23845
      _ = Θ ^ 6 := by ring
  have aux_sym_5555 : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_5336 ho, mul_le_mul_of_nonneg_right aux_sym_5336 ho₁,
    mul_le_mul_of_nonneg_right aux_sym_5555 hη, mul_le_mul_of_nonneg_right h_step_36657 ho₁]

theorem log_sqrt_le_lem_71 {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left aux_sym_7560.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem aux_le_lem_7675 {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (h_step_6812 : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) h_step_6812
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end aux_sym_10207.AuxNs5455.AuxNs2853.MeasureLogNs8

namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_of_list_lem_3 (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * aux_sym_2703 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), auxDef_11608 η m f s * ((e' s : ℝ) - e s) +
      L.sum * logSqrtNnrealDef_3 aux_sym_9065 sc h η (Fintype.card (Λ × Fin (m + 1))) (aux_sym_3824 aux_sym_9065 Θ) (Θ ^ 4) (auxDef_2730 h Θ) (Θ ^ (-c₁) / 4)
        (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (aux_decl_425 aux_sym_9065 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      logCardSumDef_2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ aux_sym_9065 * (Real.sqrt (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (aux_sym_3824 aux_sym_9065 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (aux_sym_9065 + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, h_step_20467, h_step_15431, h_step_41426⟩ := log_sqrt_le_of_list_lem_2 aux_sym_9065 c₁ hc₁ c hce F
  have h_step_23919 : 1000000 ≤ c := by omega
  have h_step_46974 : (1000000 : ℝ) ≤ c := by exact_mod_cast h_step_23919
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.aux_sym_1209
  have h_step_14675 : (1000 : ℝ) ≤ Θ := by linarith
  have h_step_11765 : (10 : ℝ) ≤ Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right h_step_46974 h_step_31917) F.log_fld_2
  have aux_sym_6804 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have h_step_5841 : (L.sum : ℝ) ≤ 2 * Θ := F.aux_sym_9794
  have h_step_17229 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.aux_sym_4947 F.aux_sym_9794
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have aux_sym_7601 : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_step_14675 h_step_23845.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.fld_748 2 (by omega)
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_4786.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (aux_decl_425 aux_sym_9065 h Θ : ℝ) := by
    refine le_trans ?_ F.fld_360
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * aux_sym_9065 + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.fld_748 _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have aux_sym_10464 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ aux_sym_4786 h_step_23329
  have h_step_25801 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hθ : ((aux_sym_2703 Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have h_step_42554 : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold aux_sym_2703
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_step_23845.le _), Real.rpow_neg h_step_23845.le, h_step_42554]
  have aux_sym_1340 : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_step_23845.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (aux_sym_2703 Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (aux_sym_2703 Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [aux_sym_1340]
  have h_step_256 : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have h_step_40367 : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) h_step_40367
  obtain ⟨aux_sym_6640, aux_sym_969, aux_sym_9068⟩ := MeasureLogNs8.aux_le_lem_7421 (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have h_step_10197 : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have h_step_18868 : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans aux_sym_969 (by linarith), aux_sym_6640, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.aux_sym_2272.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  ·
    have h_step_21851 : η ≤ 1 / 100 := by
      refine F.fld_1681.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have h_step_22233 : (m : ℝ) ≤ Θ := by
      have h_step_22576 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left h_step_22576 (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.aux_sym_4482
    have h_step_31482 := log_finset_le_lem_20 hh F.fld_2681 h_step_21851 H.aux_sym_3054 H.aux_sym_1246 H.aux_sym_2272 F.fld_2820 H.fld_807 H.aux_sym_5133 h_step_36657 h_step_22233
    have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ h_step_36435))
    have h_step_42058 : logCardSumDef_2 h η m f e' (E + 1 / Θ) =
        logCardSumDef_2 h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold logCardSumDef_2; ring
    rw [h_step_42058]
    exact MeasureLogNs8.aux_le_lem_2045 aux_sym_6640 h_step_10197 h_step_11765 h_step_31482.1 (h_step_31482.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg aux_sym_6804 hK0) h_step_17229 hP0 h_step_20467
  ·
    have aux_sym_7333 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have h_step_35520 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.fld_987])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul aux_sym_7333, Real.log_pow]
      push_cast
      exact MeasureLogNs8.aux_le_lem_7675 (Real.sqrt_nonneg _) (MeasureLogNs8.log_sqrt_le_lem_71 h_step_11765) h_step_23845.le
        h_step_31917 hℓ
    have h_step_37854 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ aux_sym_9572))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 2)
    exact MeasureLogNs8.aux_le_lem_8042 h_step_18868 aux_sym_969 h_step_14675 h_step_35520 H.fld_1432 h_step_37854 hA h_step_5841 hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right aux_sym_7601 (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ aux_sym_4786.ne', one_mul]
    have hr : 30 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact MeasureLogNs8.aux_le_lem_2520 h_step_18868 aux_sym_969 h_step_36657 H.fld_2075 aux_sym_6804 h_step_5841 h_step_17229 hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.aux_sym_4997 ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add h_step_23845, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg h_step_23845.le _)
    exact MeasureLogNs8.aux_le_lem_6149 h_step_18868 aux_sym_969 (Real.rpow_nonneg h_step_23845.le _) hε h_step_15431 h_step_41426
  ·
    have aux_sym_6142 : (0 : ℝ) < aux_sym_3824 aux_sym_9065 Θ := lt_of_lt_of_le (by positivity) F.aux_sym_4204
    have h_step_33949 : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ sc.T := by
      refine le_trans F.aux_sym_5500 ?_
      calc 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20) ≤ Θ * Θ ^ (4 * aux_sym_9065 + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * aux_sym_9065 + 21) := by ring
        _ ≤ sc.T := F.fld_748 _ (by omega)
    exact MeasureLogNs8.aux_le_lem_5884 h_step_14675 aux_sym_6804 h_step_5841 hl h_step_31917 hℓ (Real.log_le_log aux_sym_6142 h_step_33949)
  ·
    intro δ' aux_sym_5513
    have h_step_40367 : 100 / (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (aux_sym_10464.trans h_step_25801))
        (by norm_num)
    exact MeasureLogNs8.aux_le_lem_2802 h_step_18868 aux_sym_969 h_step_14675 aux_sym_5513 H.fld_2075 aux_sym_6804 h_step_5841 h_step_17229 hl
      (inv_nonneg.mpr aux_sym_4786.le) h_step_25801 (by positivity) h_step_40367 (Real.sqrt_nonneg η)

end aux_sym_10207.AuxNs5455.AuxNs2853
