module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1896ConvexMeasure1020
public import Proofs.ConvexMeasure.ConvexMeasureNs1420ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs470ConvexMeasure280
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
public import Proofs.ConvexMeasure.FilterMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs2068

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

set_option maxHeartbeats 800000 in
theorem log_le_lem_1630 {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (h_step_hyp_47444 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_2356 : (0 : ℝ) < Θ ^ 2 := by positivity
  have h_le_hyp_11598 : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have h_le_hyp_2042 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_15066 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_step_hyp_19456 : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have h_le_hyp_2602 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_ne_zero_hyp_1506 : 0 < G := lt_of_lt_of_le val_fld_2864 h_step_hyp_47444
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with h_step_hyp_2560
  have hss : s * s = G := Real.mul_self_sqrt h_ne_zero_hyp_1506.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans h_step_hyp_47444)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have prop_fld_854 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have h_le_hyp_6126 : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have h_step_hyp_61424 : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 h_step_hyp_47444 val_fld_2864.le (by positivity)
        _ = G ^ 3 := by ring
    have h_step_hyp_59286 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have h_log_le_hyp_990 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log h_step_hyp_61424 hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [h_log_le_hyp_990]; linarith
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have h_le_hyp_7448 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have h_dvd_hyp_98 : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    have h_supp_mem_hyp_60 : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have val_fld_4718 : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left val_fld_4718 (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL h_le_hyp_4022 (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have h_le_hyp_13324 : Θ ^ 20 ≤ G := h_le_hyp_2602.trans (hT.trans h_step_hyp_47444)
          have val_fld_5996 : N ≤ G / 2 := by linarith
          have h_dvd_hyp_186 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right val_fld_5996 h_ne_zero_hyp_1506.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have h_le_hyp_4810 : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right h_le_hyp_4810 hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this h_ne_zero_hyp_1506.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg val_fld_2864.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with h_step_hyp_45322
    have h_ne_hyp_304 : t * t = T := Real.mul_self_sqrt val_fld_2864.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h_le_hyp_11928 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have h_le_hyp_9944 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right h_le_hyp_9944 val_fld_2864.le
      _ = t⁻¹ := by rw [← h_ne_hyp_304, div_mul_eq_div_div, div_self matrix_linear_exists_lem_1318.ne', one_div]


theorem convex_measure_prop_lem_1760 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : MatrixLinearNs1586 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (hB : MatrixLinearNs1134 B) :
    w.ConvexMeasureNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) (sc.G ^ 2) (sc.G ^ 2) (ConvexMeasureNs1482.tendstoDef sc 4) := by
  classical
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => B ω α)).1 hB
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have hcard : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by simp [MatrixLinearNs1586]
  set N : ℝ := ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) with h_step_hyp_57466
  have hN1 : 1 ≤ N := by rw [h_step_hyp_57466]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [h_step_hyp_57466, hcard]; push_cast
    have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := log_le_lem_1630 hΘ hT h_step_hyp_47444 hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have h_step_hyp_24144 : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have h_le_hyp_4022 := Real.log_nonneg h_step_hyp_24144
  have h_ne_zero_hyp_280 : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have h_dvd_hyp_186 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have h_le_hyp_1458 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this h_ne_zero_hyp_1506
  have prop_fld_854 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) h_le_hyp_1458 3
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_dvd_hyp_186 (by norm_num)) prop_fld_854 (by positivity)
            (by positivity)) h2 h_ne_zero_hyp_280 (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ val_fld_2938 (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ h_ne_zero_hyp_1506.le (le_div_self h_ne_zero_hyp_1506.le sc.polynomial_rings_lt_lem_40 he1) 20
      _ ≤ sc.ω.Λ := sc.prop_fld_1558
  have hx := ArtinDedekindLSeries.ConvexMeasureNs470.convex_measure_prop_of_card_lem_10 (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω val_fld_2938 (inv_pos.2 val_fld_2864)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.tot_deg_le_lem_36.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem log_le_lem_1592 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B →
      (∃ R AbelianHeightsNs314 e : ℝ, w.ConvexMeasureNs14 ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) R AbelianHeightsNs314 e ∧ R ≤ sc.G ^ 64 ∧ AbelianHeightsNs314 ≤ sc.G ^ 64 ∧ e ≤ ConvexMeasureNs1482.tendstoDef sc 4) ∧
      (∃ R AbelianHeightsNs314 e : ℝ, w.ConvexMeasureNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) R AbelianHeightsNs314 e ∧ R ≤ sc.G ^ 2 ∧ AbelianHeightsNs314 ≤ sc.G ^ 2 ∧ e ≤ ConvexMeasureNs1482.tendstoDef sc 4) ∧
      norm_integral_eq_of_measurable_lem ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ≤ Θ ^ C := by
  obtain ⟨artinGaloisDef_132, hcx⟩ := ConvexMeasureNs1896.log_le_lem_1380
  refine ⟨6, artinGaloisDef_132 + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS R' hR1 h_le_hyp_668 sc' h_exp_le_hyp_114 hω hT hG hn Q' _ hQ h_log_hyp_64 K J' B hB
  have h_step_hyp_17974 := hE.polynomial_rings_exists_lem_300
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
  have h_eq_hyp_7168 : ∀ k, k ≤ artinGaloisDef_132 + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hS.prop_fld_538
  obtain ⟨⟨⟨-, -⟩, hK, h_le_hyp_7728, h_step_hyp_55652, -⟩, -, -, -⟩ := hE
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_mem_hyp_1064 : sc.T ^ 2 ≤ sc.T ^ (artinGaloisDef_132 + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058.le; positivity)
  have h_le_hyp_2834 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_le_hyp_7728
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ val_fld_1420).trans hS.prop_fld_540
    exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have h_le_hyp_1090 : sc'.T ≤ ϖ := by
    rw [hT, hS.val_fld_4342]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_le_hyp_4038 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.val_fld_4342]
    have h_ne_zero_hyp_1696 : 0 ≤ g.β := g.val_fld_5168.le
    nlinarith
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (h_exp_le_hyp_114.mono (by omega)) Θ hΘ (by rw [hT]; exact h_eq_hyp_7168 artinGaloisDef_132 (by omega)) κ m hS.prop_fld_1336 h_le_hyp_6188
    hS.val_fld_5624 ϖ R' h_le_hyp_1090 h_le_hyp_4038 (by rw [hG]; exact hR1) (by rw [hG]; exact h_le_hyp_668) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ h_le_hyp_5008 (by omega))) (by rw [hT]; exact h_log_hyp_64) _ K B hB
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc' 4 = ConvexMeasureNs1482.tendstoDef sc 4 := by unfold ConvexMeasureNs1482.tendstoDef; rw [hT]
  rw [hG, h_sum_hyp_8] at hx
  have hp := convex_measure_prop_lem_1760 J' hΘ (h_eq_hyp_7168 40 (by omega)) hS.val_fld_5624 h_le_hyp_6188 B hB
  have hxn := ConvexMeasureNs1420.convex_measure_prop_lem_696 hS h_exp_le_hyp_114.polynomial_rings_exists_lem_300 hn (by rw [hT] at h_le_hyp_1090; linarith) R' K B hB
  have hpn := ConvexMeasureNs1132.convex_measure_prop_lem_132 h_step_hyp_17974 hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num))⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs2068
