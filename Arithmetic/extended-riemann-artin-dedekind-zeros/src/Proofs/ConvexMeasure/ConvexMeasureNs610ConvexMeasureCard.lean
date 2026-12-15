module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs610

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_card_lem_8 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : towerBound → Γ) (Z : towerBound → Γ') (hB : Loc B') (IsConvexMeasureExistsPred82 : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx : ∀ i, w.ConvexMeasureNs14 (x i) G G e) :
    w.ConvexMeasureNs14 (absDef_484 Z (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have val_fld_5458 : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ val_fld_5822)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have h_mem_hyp_248 : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have h_ne_zero_hyp_2010 : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have h_step_hyp_55322 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C val_fld_5594 hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := h_mem_hyp_248
  have h_le_hyp_12222 : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity) hP0.le
  have h_le_hyp_10504 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 5 by norm_num)) hP0.le
  have h_step_hyp_47444 : 4000 * T ≤ G := by
    have := h_step_hyp_55322 4000 (by norm_num) (by norm_num)
    linarith
  have h_le_hyp_5632 : 4 * P * T ≤ G := by
    have := h_step_hyp_55322 4 (by norm_num) (by norm_num)
    linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_le_hyp_64 : 100 ≤ G := by linarith
  have h_le_hyp_10348 : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos h_ne_zero_hyp_1506 k]
  have h_step_hyp_40434 : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := h_le_hyp_10348 k; nlinarith [pow_pos h_ne_zero_hyp_1506 k]
  have h_le_hyp_13884 : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506.le
  have h_le_hyp_6392 : G ≤ T * G := le_mul_of_one_le_left h_ne_zero_hyp_1506.le val_fld_5822
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have h_le_hyp_13278 : 0 < e₀ := by rw [he₀]; positivity
  have prop_fld_1244 : 0 < δ := by rw [hδ]; positivity
  have h_le_hyp_3900 : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ val_fld_5822)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have h_step_hyp_53448 : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [h_step_hyp_26958]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [h_step_hyp_26958]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have h_le_hyp_12680 : 0 < S₁ := by rw [hS₁]; positivity
  have h_le_hyp_13156 : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have h_le_hyp_7976 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_le_hyp_13278]
    linarith
  obtain ⟨h_step_hyp_4274, h_step_hyp_22250⟩ : ∃ h_step_hyp_4274 : ℝ, h_step_hyp_4274 = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have h_log_hyp_282 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, h_step_hyp_53448]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have h_ne_zero_hyp_662 : 0 ≤ h_step_hyp_4274 := by
    rw [h_step_hyp_22250]
    positivity
  have h_le_hyp_13250 : h_step_hyp_4274 ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := h_step_hyp_40434 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact h_log_hyp_282.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact h_step_hyp_55322 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [h_step_hyp_22250]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := log_prime_sum_iff_lem_2 (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have h_step_hyp_27026 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have h_step_hyp_48482 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have h_eq_hyp_246 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := K) (by rw [h_step_hyp_26958]; simp) (by rw [h_step_hyp_26958]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) val_fld_2938 h_ne_zero_hyp_1506.le h_le_hyp_13278 h_le_hyp_3900
    (by norm_num) hS₁ h_step_hyp_27026).1
  simp only [one_smul] at hsum
  rw [← h_step_hyp_22250] at hsum
  obtain ⟨y, hy, h_step_hyp_37684⟩ := hsum
  have hF := artin_galois_prop_lem_1498 w hB (N := T) (e := e₀) val_fld_5822 h_le_hyp_13278 h_le_hyp_3900 hH
  obtain ⟨z, hz, h_diff_hyp_86⟩ := hF
  have h_norm_le_hyp_36 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, h_step_hyp_53448]; ring
  have h_le_hyp_7134 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [h_norm_le_hyp_36]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)
      _ ≤ G := h_step_hyp_55322 10 (by norm_num) (by norm_num)
  have h_step_hyp_42790 : 2000 * (T + 1) ≤ G := by linarith
  have val_fld_2790 : G ≤ G ^ 4 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_step_hyp_21148 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have val_fld_4290 : G ^ 3 ≤ G ^ 4 := h_step_hyp_40434 3
  have val_fld_4718 : G ^ 2 ≤ G ^ 3 := h_step_hyp_40434 2
  have h_lt_hyp_2082 : G ≤ G ^ 2 := by simpa using h_step_hyp_40434 1
  have h_le_hyp_1216 : 100 * G ^ 3 ≤ G ^ 4 := h_le_hyp_10348 3
  have h_le_hyp_7690 : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_6104, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := h_step_hyp_4274) (B' := 2000 * (T + 1)) h_le_hyp_7690
    (by linarith)
    (by linarith) (by linarith) h_step_hyp_48482 hy hz
  obtain ⟨ComplexAnalyticNs166, h_supp_mem_hyp_58⟩ : ∃ ComplexAnalyticNs166 : ℝ, ComplexAnalyticNs166 = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨IsPolynomialRingsNeZeroPred10, h_step_hyp_31994⟩ : ∃ IsPolynomialRingsNeZeroPred10 : ℝ, IsPolynomialRingsNeZeroPred10 = h_step_hyp_4274 + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← h_supp_mem_hyp_58, ← h_step_hyp_31994] at core_arithmetic_eq_lem_15176
  have h_le_hyp_6020 : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have h_lt_hyp_1616 : 0 < ComplexAnalyticNs166 := by rw [h_supp_mem_hyp_58]; linarith
  have h_le_hyp_596 : 1 ≤ T * G := by nlinarith
  have h_le_hyp_914 : ComplexAnalyticNs166 ≤ 10 * T * G := by rw [h_supp_mem_hyp_58]; linarith
  have h_le_hyp_1912 : ComplexAnalyticNs166 + 1 ≤ 11 * T * G := by linarith
  have h_log_le_hyp_990 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith)
  have h_log_le_hyp_1070 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  have h_le_hyp_10662 : IsPolynomialRingsNeZeroPred10 ≤ 4 * G ^ 3 := by
    rw [h_step_hyp_31994, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := h_step_hyp_55322 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, h_step_hyp_62672⟩ : ∃ NE : ℕ, NE = ⌈(4 * ComplexAnalyticNs166 / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_252 : (4 * ComplexAnalyticNs166 / δ) ^ 2 ≤ NE := by rw [h_step_hyp_62672]; exact Nat.le_ceil _
  have h_lt_hyp_1940 : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) h_le_hyp_252
    exact_mod_cast this
  have hq : 4 * ComplexAnalyticNs166 / δ = 16 * P * T * ComplexAnalyticNs166 := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have h_le_hyp_2234 : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * ComplexAnalyticNs166 / δ) ^ 2 + 1 := by rw [h_step_hyp_62672]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * ComplexAnalyticNs166 / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * ComplexAnalyticNs166) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ val_fld_5822))
        (one_le_pow₀ val_fld_2938)
    linarith
  have h_step_hyp_50318 : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have h_le_hyp_14920 : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := h_le_hyp_2234
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_step_hyp_10106 : G ^ 4 ≤ G ^ 5 := h_step_hyp_40434 4
  have h_le_hyp_10636 : 100 * G ^ 4 ≤ G ^ 5 := h_le_hyp_10348 4
  obtain ⟨w', hw', h_finrank_le_hyp_32, -⟩ := log_sqrt_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := ComplexAnalyticNs166) (B := IsPolynomialRingsNeZeroPred10) (by linarith) (by linarith) IsConvexMeasureExistsPred82 core_arithmetic_eq_lem_15176 h_lt_hyp_1940 h_le_hyp_14920 one_pos le_rfl h_eq_hyp_246
  have hsq : 4 * ComplexAnalyticNs166 / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le h_le_hyp_252
  have h_le_hyp_7788 : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have h_eq_hyp_7502 : 2 * ComplexAnalyticNs166 / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ h_le_hyp_7788]
    have : 2 * ComplexAnalyticNs166 = δ / 2 * (4 * ComplexAnalyticNs166 / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (ComplexAnalyticNs166 + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (ComplexAnalyticNs166 + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) h_le_hyp_1912 (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 val_fld_2864.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : IsPolynomialRingsNeZeroPred10 ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have h_step_hyp_46560 : dist y (core_arithmetic_prop_lem_1546 Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := h_step_hyp_37684
    have h_step_hyp_58054 : dist z (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ e₀ := h_diff_hyp_86
    have h_le_hyp_5930 : dist v (y ⊞₂ z) ≤ δ := h_eq_hyp_6104
    have h_step_hyp_3206 : dist w' (absDef_484 Z v) ≤ δ + 2 * ComplexAnalyticNs166 / Real.sqrt NE := h_finrank_le_hyp_32
    have core_arithmetic_eq_lem_3242 : dist (absDef_484 Z v) (absDef_484 Z (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ≤
        dist v (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.core_arithmetic_le_lem_4532 Z _ _
    have has_deriv_eq_lem_62 : dist (y ⊞₂ z) (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
        dist y (core_arithmetic_prop_lem_1546 Finset.univ x) + dist z (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
    have h_poly_hyp_102 := dist_triangle v (y ⊞₂ z) (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have h_eq_hyp_7690 := dist_triangle w' (absDef_484 Z v) (absDef_484 Z (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))
    have witt_subspace_eq_lem_1574 : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have h_step_hyp_45116 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 h_le_hyp_13278.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, h_step_hyp_45116, h4]
    have h_le_hyp_7578 : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, h_poly_hyp_102, h_eq_hyp_7690, h_step_hyp_46560, h_step_hyp_58054, h_le_hyp_5930, h_step_hyp_3206, h_eq_hyp_7502, witt_subspace_eq_lem_1574, h_le_hyp_7578, hfin]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs610
