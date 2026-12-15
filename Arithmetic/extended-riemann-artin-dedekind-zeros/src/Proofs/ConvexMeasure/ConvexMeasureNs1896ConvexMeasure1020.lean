module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasure1624
public import Proofs.ConvexMeasure.ConvexMeasureNs508Log
public import Proofs.ConvexMeasure.FilterMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1896

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem convex_measure_prop_lem_1020 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : ConvexMeasureNs1216 K Q) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem core_arithmetic_eventually_lem_2 {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (h_le_hyp_11988 : m ≤ G) (hσ : 1 ≤ σ)
    (h_le_hyp_2642 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_le_hyp_13034 : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have h_le_hyp_15230 : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right h_le_hyp_2642 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have diff_on_diff_exists_lem_8 : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 h_le_hyp_15230
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_log_le_hyp_998 : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) val_fld_2938; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul h_le_hyp_11988 h_le_hyp_2642 (by linarith) h_ne_zero_hyp_1506.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have val_fld_3692 : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem polynomial_rings_le_lem {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have diff_on_diff_exists_lem_8 : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have val_fld_4290 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      have matrix_linear_eq_lem_9940 : 0 ≤ G ^ 61 := by positivity
      have matrix_linear_eq_lem_662 : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, matrix_linear_eq_lem_662]; nlinarith

private theorem combinatorics_graph_le_lem_848 {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (h_step_hyp_47444 : T ≤ G) (h_le_hyp_7224 : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_le_hyp_13034 : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    linarith
  have val_fld_5644 : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_le_hyp_2828 : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_le_hyp_7224 val_fld_2864.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) val_fld_2864]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) val_fld_2864]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with h_step_hyp_45322
  have h_ne_hyp_304 : t * t = T := Real.mul_self_sqrt val_fld_2864.le
  have matrix_linear_exists_lem_1318 : 0 < t := Real.sqrt_pos.mpr val_fld_2864
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← h_ne_hyp_304, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem log_le_lem_1380 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (B : towerBound → MatrixLinearNs796 (κ := κ) Q), MatrixLinearNs1134 B →
      w.ConvexMeasureNs14 ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (ConvexMeasureNs1482.tendstoDef sc 4) := by
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.Filter.ConvexMeasureNs1508.log_le_lem_1194
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ prop_fld_1586 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R' h_le_hyp_1090 h_le_hyp_4038 h_le_hyp_3638 h_le_hyp_11810 Q _ hQ h_log_le_hyp_894 a K B hB
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_5438 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
  have h_eq_hyp_7790 : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have val_fld_2790 : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_5124 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ h_le_hyp_10286 (by omega)
    linarith
  have h_step_hyp_21622 : ConvexMeasureNs1330 c₀ sc g := h_le_hyp_8786.mono (by omega)
  have h_step_hyp_27444 : ConvexMeasureNs1216 ((g.β * sc.T) ^ c₀) Q :=
    convex_measure_prop_lem_1020 (pow_le_pow_right₀ h_le_hyp_8786.convex_measure_le_lem_1900 (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g h_step_hyp_21622 Θ hΘ h_le_hyp_5438 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R' h_le_hyp_1090 h_le_hyp_4038 h_le_hyp_3638 h_le_hyp_11810 Q h_step_hyp_27444 h_log_le_hyp_894 a K B hB
  set G := sc.G with h_step_hyp_17858
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_62168
  have h_le_hyp_4022 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_ne_zero_hyp_832 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have h_le_hyp_2642 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := h_le_hyp_4042.trans h_le_hyp_5124
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) val_fld_2864.le) h_ne_zero_hyp_832 h_le_hyp_4022 (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ val_fld_2938
    linarith
  have hcard : Real.log (Fintype.card (MatrixLinearNs796 (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (MatrixLinearNs796 (κ := κ) Q) : ℝ) = ∏ α : MatrixLinearNs1586 κ m, (Q α.2 : ℝ) := by
      simp [MatrixLinearNs796, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (h_log_le_hyp_894 α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have h_step_hyp_40434 : G ≤ G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
  have val_fld_4290 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) val_fld_2790 3
    norm_num at this ⊢; linarith
  have h_le_hyp_2708 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ val_fld_2938 (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have val_fld_3424 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : PolynomialRingsNs52.ConvexMeasureNs508.ConvexMeasureNs326 (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_2938 (by omega)
      exact h2.trans (h3.trans h_le_hyp_8786.prop_fld_1558)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := h_le_hyp_6188.trans (h_le_hyp_5124.trans h_step_hyp_47444)
    linarith
  have h_le_hyp_11988 : (m : ℝ) ≤ G := h_le_hyp_6188.trans (h_le_hyp_5124.trans h_step_hyp_47444)
  have hR := core_arithmetic_eventually_lem_2 val_fld_2790 h_le_hyp_11988 hσ1 h_le_hyp_2642
  have key := PolynomialRingsNs52.ConvexMeasureNs508.log_prop_of_card_lem hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) val_fld_2938, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) val_fld_2938),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have h_step_hyp_42530 : G ≤ G ^ 54 := le_self_pow₀ val_fld_2938 (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact polynomial_rings_le_lem val_fld_2790
  · push_cast
    exact combinatorics_graph_le_lem_848 h_eq_hyp_7790 h_step_hyp_47444 (h_le_hyp_6188.trans h_le_hyp_5124)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1896
