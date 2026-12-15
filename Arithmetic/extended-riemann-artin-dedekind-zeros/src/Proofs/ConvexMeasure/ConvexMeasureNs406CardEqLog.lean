module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs406

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem card_eq_of_log_lem_2 {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.ConvexMeasureNs14 x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have core_arithmetic_exists_lem_630 : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), convex_measure_eq_lem_2438]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, convex_measure_eq_lem_2438]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, convex_measure_eq_lem_2852]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_le_hyp_1392 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have core_arithmetic_eq_lem_22782 := hinv ((b : ℝ) - 1) (by linarith)
    have h_le_hyp_14128 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_le_hyp_12962 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_eq_hyp_5188 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_step_hyp_42998 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_step_hyp_18248 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508.log_prop_lem_12 (w := w) sc.ω hS h_eq_hyp_5188 hRb h_step_hyp_42998 h_step_hyp_18248 hΛ hxa hyb
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_subset_hyp_216 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := sum_mem_lem_336 (r := rel) hbase core_arithmetic_exists_lem_630 (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toArtinGaloisNs814.approx _ (h_step_hyp_7040 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem core_arithmetic_le_lem_4320 {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_eq_hyp_1070 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_le_hyp_1528
  have val_fld_2864 : (0 : ℝ) < T := by linarith only [val_fld_5822]
  refine ⟨h_le_hyp_1528, le_trans (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_eq_hyp_1070,
    le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) h_eq_hyp_1070, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right h_eq_hyp_1070 val_fld_2864.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ val_fld_5822) h1
  have h_le_hyp_13034 : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans h_le_hyp_1528 (le_self_pow₀ val_fld_5822 (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := h_le_hyp_13034

theorem convex_measure_le_lem_294 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith only [val_fld_5822]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have deriv_coeff_nat_deg_le_lem_6 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := deriv_coeff_nat_deg_le_lem_6 ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have h_dvd_hyp_98 : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have h_step_hyp_48100 : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [h_step_hyp_48100]
    nlinarith only [h_dvd_hyp_98, h0]


theorem convex_measure_le_lem_3692 {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_hyp_47444 : T ≤ G) (prop_fld_1538 : 0 ≤ M) (h_step_hyp_29554 : M ≤ T) (h_le_hyp_10326 : 1 ≤ ρ) (h_le_hyp_4874 : ρ ≤ T) (h_le_hyp_4022 : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_26376 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_3222 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_hyp_15254 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_hyp_15460 : 2 * T ≤ G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_step_hyp_34226 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_3352 : T ≤ T * G := le_mul_of_one_le_right val_fld_2864.le val_fld_2938
  have h_step_hyp_1954 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_29554 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_15460 h_ne_zero_hyp_1506.le
    linarith
  have polynomial_rings_le_lem_1128 : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_15254 h_ne_zero_hyp_1506.le
    linarith
  have polynomial_rings_le_lem_1056 : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right val_fld_6406 h_ne_zero_hyp_1506.le
  have h_step_hyp_206 : T ≤ T * G := le_mul_of_one_le_right val_fld_2864.le val_fld_2938
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this val_fld_2864.le
    have h5 : T * T = T ^ 2 := by ring
    have core_arithmetic_eq_lem_23628 : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) val_fld_2938
    linarith
  refine ⟨hM2, hM2.trans h_step_hyp_34226, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul h_le_hyp_4874 h_step_hyp_1954 (by positivity) val_fld_2864.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ val_fld_2864.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem log_le_lem_306 {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_hyp_47444 : T ≤ G) (prop_fld_1538 : 0 ≤ M) (h_step_hyp_29554 : M ≤ T) (h_le_hyp_10326 : 1 ≤ ρ) (h_le_hyp_4874 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_26376 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_3222 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_hyp_15254 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_hyp_15460 : 2 * T ≤ G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_step_hyp_34226 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_log_le_hyp_990 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith)
  have h_log_hyp_540 : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_log_le_hyp_192 : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have h_step_hyp_206 : T ≤ T * G := le_mul_of_one_le_right val_fld_2864.le val_fld_2938
  have h_step_hyp_1954 : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_29554 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) h_log_le_hyp_192
  have h_le_hyp_2772 : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h_log_hyp_540 h_log_le_hyp_192 (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have h_le_hyp_10442 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul val_fld_6406 h_step_hyp_40434 (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have h_step_hyp_26952 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_step_hyp_29554 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left h_le_hyp_2772 val_fld_2864.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have matrix_linear_eq_lem_9940 : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_le_hyp_10420 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h_le_hyp_10420 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have mvpoly_poly_eq_lem_1986 : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul h_le_hyp_4874 h_step_hyp_26952 (by positivity) val_fld_2864.le
      have h2 := mul_le_mul_of_nonneg_right h_le_hyp_3222 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have h_log_le_hyp_544 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_log_le_hyp_868 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
    have polynomial_rings_eq_lem_4406 : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h_log_le_hyp_544 h_log_le_hyp_868
        (by positivity)
    have polynomial_rings_eq_lem_3516 : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have polynomial_rings_exists_lem_690 : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have core_arithmetic_le_lem_4402 : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have h_norm_lt_hyp_10 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ val_fld_2938 (show 6 ≠ 0 by norm_num)
      linarith
    have val_fld_2500 : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have h_le_hyp_11598 : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [h_le_hyp_11598]
      exact mul_le_mul_of_nonneg_right core_arithmetic_le_lem_4402 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem convex_measure_le_lem_3708 {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_step_hyp_47444 : T ≤ G) (h_step_hyp_29554 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_26376 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have val_fld_6406 : T ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_3222 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_le_hyp_15254 : 163 * T ^ 2 ≤ G := by linarith
  have h_le_hyp_15460 : 2 * T ≤ G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_step_hyp_34226 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right h_step_hyp_29554 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he val_fld_2864.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) val_fld_2864]
    have h1 := mul_le_mul_of_nonneg_right h_step_hyp_29554 val_fld_2864.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) val_fld_2864]
    linarith
  have core_arithmetic_le_lem_3474 : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le val_fld_2864 (h_step_hyp_47444.trans h_step_hyp_40434)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end ArtinDedekindLSeries.ConvexMeasureNs406
