module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364

public import Proofs.ConvexMeasure.ConvexMeasureNs1324Swap
public import Proofs.ConvexMeasure.ConvexMeasureNs1708ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs156ZmodPrimeLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1110PolynomialRingsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3742CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureUnit
public import Proofs.ConvexMeasure.ConvexMeasureNs1120SumLe944

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.MatrixLinearNs

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_4376 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      D.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
      D.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂
        hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) →
      k * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) := by
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ConvexMeasureNs156.convex_measure_le_lem_144 hS (c₁ + 8)
  obtain ⟨cS, h_eq_hyp_4264⟩ := ConvexMeasureNs1324.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := ConvexMeasureNs1708.convex_measure_le_lem_3318 hS
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs2110.convex_measure_le_lem_896 hS (c₁ + 8)
  refine ⟨mvpoly_poly_eq_lem_1628 + cS + cN + coreArithmeticDef_2748 + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188
    h_step_hyp_55406 J k ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hU s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 h_le_hyp_866 hDz h_step_hyp_17800 h_step_hyp_33960
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [h_step_hyp_45322]; exact inv_pos.mpr (pow_pos val_fld_2864 _)
  have h_eq_hyp_7790 : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := h_le_hyp_13692.trans (le_self_pow₀ val_fld_5822 (by omega))
  have h_le_hyp_4366 : t ≤ 1 / 100 := by
    rw [h_step_hyp_45322, one_div]; exact inv_anti₀ (by norm_num) h_eq_hyp_7790
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [h_step_hyp_45322, pow_add]; field_simp
  have h_step_hyp_19836 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans h_step_hyp_19836
  have h_le_hyp_7428 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_3136 : 1 ≤ lo := h_step_hyp_16530.trans h_le_hyp_11510
  have h_sum_le_hyp_10 : (1 : ℝ) ≤ hi := h_le_hyp_3136.trans hlh
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := by linarith
  have h_coeff_eq_hyp_48 : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_7428 h_le_hyp_11494
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_step_hyp_19836
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.prop_fld_2172 P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.computable_exists_lem_38 P0 hP0).2
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_step_hyp_11512
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left h_log_hyp_74 core_arithmetic_le_lem_1142
    linarith [sc.log_le_fld_60]
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans h_le_hyp_8126
  have h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.log_fld_2 α).trans (by linarith)
  obtain ⟨D', hg', hR', h_prod_hyp_16, h_eq_hyp_8634, h_step_hyp_47996, h_step_hyp_36618, matrix_linear_mem_of_ideal_lem_42⟩ :=
    h_eq_hyp_4264 c (by omega) w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J ν h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 hi (h_le_hyp_11510.trans hlh) h_le_hyp_4526 R hR1 h_step_hyp_51218
      h_le_hyp_668 B' Z hU D h_le_hyp_866 hDz h_step_hyp_33960
  have h_step_hyp_44056 := hN c (by omega) w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_le_hyp_3136 sc.T h_le_hyp_7224 h_step_hyp_55370 J
  have h_step_hyp_6686 := hN c (by omega) w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_le_hyp_3136 Θ h_le_hyp_6188 h_step_hyp_55406 J
  set Y := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with h_step_hyp_54166
  have h_norm_lt_hyp_22 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg val_fld_2864.le val_fld_2864.le
    linarith
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem Y ≤ 4 * sc.T :=
    CoreArithmeticNs3742.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) (by linarith) ((h_step_hyp_44056 s h_exp_le_hyp_142 B' Z hU).1.trans h_norm_lt_hyp_22)
  have h_abs_le_hyp_90 : ∀ u : Fin k, norm_integral_eq_of_measurable_lem ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ 4 * sc.T := fun u =>
    CoreArithmeticNs3742.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) (by linarith) ((h_step_hyp_44056 (ν u) (h_step_hyp_12624 u) B' Z hU).2.1.trans h_norm_lt_hyp_22)
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ 4 * sc.T :=
    CoreArithmeticNs3742.combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) (by linarith) ((h_step_hyp_44056 s h_exp_le_hyp_142 B' Z hU).2.2.trans h_norm_lt_hyp_22)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with h_step_hyp_62146
  set MvpolyPolyStruct30 : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with h_step_hyp_44656
  have h_ne_zero_hyp_1144 : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have h_lt_hyp_1032 : 0 ≤ η := by rw [h_step_hyp_62146]; have := mul_nonneg h_ne_zero_hyp_1144 matrix_linear_exists_lem_1318.le; linarith
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := h_le_hyp_4366.trans (by norm_num)
  have h_le_hyp_12678 : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 h_ne_zero_hyp_1144
    rw [h_step_hyp_62146]; linarith
  have h_le_hyp_8064 : MvpolyPolyStruct30 ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left val_fld_5822 h_ne_zero_hyp_1144
    rw [h_step_hyp_44656]; linarith
  have h_not_hyp_112 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ η := fun u =>
    (h_step_hyp_47996 u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) matrix_linear_exists_lem_1318.le
      rw [h_step_hyp_62146]; linarith)
  have h_step_hyp_40338 : dist (D'.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ η := h_step_hyp_36618.trans (by
    have := mul_nonneg h_le_hyp_11494 matrix_linear_exists_lem_1318.le
    rw [h_step_hyp_62146]; linarith)
  have h_le_hyp_776 : ∀ u, norm_integral_eq_of_measurable_lem (D'.z u) ≤ MvpolyPolyStruct30 := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := CoreArithmeticNs3742.core_arithmetic_le_lem_6364 (D'.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B'))
      have h2 : norm_integral_eq_of_measurable_lem (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ hi * (4 * sc.T) := by
        rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left h_ne_zero_hyp_980 (by linarith)
      have h3 := mul_nonneg h_le_hyp_11494 val_fld_2864.le
      rw [h_step_hyp_44656]; linarith
    | cast u =>
      have h1 := CoreArithmeticNs3742.core_arithmetic_le_lem_6364 (D'.z u.castSucc) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))
      have h2 : norm_integral_eq_of_measurable_lem (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]; exact mul_le_mul_of_nonneg_left (h_abs_le_hyp_90 u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) val_fld_2864.le
      have h4 := h_not_hyp_112 u
      rw [h_step_hyp_44656]; linarith
  have h_step_hyp_14930 : ∀ u : Fin k, D'.g u.castSucc = convexMeasureDef_306 (ν u) := fun u => by rw [hg']; exact h_eq_hyp_986 u
  have h_ne_zero_hyp_698 : D'.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty := by rw [hg']; exact h_step_hyp_17800
  have h_step_hyp_55342 := hP c (by omega) w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ'
    hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ B' Z hU s h_exp_le_hyp_142 h_sum_hyp_34 D' h_step_hyp_14930 h_ne_zero_hyp_698 η MvpolyPolyStruct30 h_lt_hyp_1032 h_le_hyp_12678 h_le_hyp_8064 h_le_hyp_776 h_not_hyp_112 h_step_hyp_40338
  have h_le_hyp_10292 : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' Z) hU
  have hy : w.ConvexMeasureNs14 Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC J s h_exp_le_hyp_142 _ h_le_hyp_10292
  have hy0 : Y.integrable_integral_eq_of_tendsto_lem = 0 := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).mean _ h_le_hyp_10292
  have h_le_hyp_1782 : 1 ≤ H := hC.convex_measure_eq_zero_lem_708
  have h_log_hyp_370 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.log_le_fld_70
    have h4 := mul_le_mul_of_nonneg_right h_le_hyp_13692 val_fld_2864.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    h_log_hyp_370 _ (h_step_hyp_12624 v)
  have h_step_hyp_59286 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := h_log_hyp_370 _ h_exp_le_hyp_142
  set S : ℝ := 2 * (D'.PolynomialRingsNs1248 : ℝ) + sc.G ^ 4 + 2 with h_step_hyp_43226
  have h_eq_hyp_1778 : (D'.PolynomialRingsNs1248 : ℝ) = (k + 1) * R := by
    unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have h_step_hyp_42246 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg h_le_hyp_11494 (pow_nonneg (by linarith) 5)
    linarith
  have h_step_hyp_14040 : (1 : ℝ) ≤ D'.PolynomialRingsNs1248 := by
    rw [h_eq_hyp_1778]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_step_hyp_53260
  have h_le_hyp_568 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_le_hyp_12250 : (D'.PolynomialRingsNs1248 : ℝ) ≤ 2 * X ^ 8 := by
    rw [h_eq_hyp_1778]; exact CoreArithmeticNs3742.core_arithmetic_le_lem_2852 val_fld_5822 h_step_hyp_47444 h_step_hyp_16530 h_le_hyp_11818 (by linarith) h_le_hyp_668
  have h_le_hyp_6346 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d (h_prod_hyp_16 v)
  have h_step_hyp_56438 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => h_eq_hyp_8634 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact CoreArithmeticNs3742.core_arithmetic_le_lem_3938 val_fld_5822 h_step_hyp_47444 h_step_hyp_16530 h_le_hyp_11818 h_le_hyp_568 h_coeff_eq_hyp_48 (by linarith) h1
  have h_eq_hyp_6070 := CoreArithmeticNs1110.log_abs_prop_lem (PolynomialRingsNs1248 := (D'.PolynomialRingsNs1248 : ℝ)) (MatrixLinearNs2022 := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    h_le_hyp_13692 h_step_hyp_47444 h_step_hyp_16530 h_step_hyp_14040 h_le_hyp_12250 h_le_hyp_6346 h_step_hyp_56438 hΛ (by omega) h_step_hyp_45322 h_step_hyp_43226
  have h_sum_mem_hyp_72 : convex_measure_eq_lem_7126 w D' sc.T + (logPrimeSumDef_6 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.PolynomialRingsNs1248 : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.PolynomialRingsNs1248 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.PolynomialRingsNs1248))) +
        (∑ v, w.d.D (D'.z v) + (D'.PolynomialRingsNs1248 : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.PolynomialRingsNs1248 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.PolynomialRingsNs1248)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold convex_measure_eq_lem_7126 logPrimeSumDef_6; ring
  obtain ⟨K, hK0, h_step_hyp_48708, h_step_hyp_52528⟩ := CoreArithmeticNs1110.polynomial_rings_le_of_poly_coeff_lem_6 (ε := 2 * t)
    (A := convex_measure_eq_lem_7126 w D' sc.T + (logPrimeSumDef_6 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.val_fld_550 matrix_linear_exists_lem_1318.le (by rw [h_sum_mem_hyp_72]; exact h_eq_hyp_6070)
  have hε : 2 * t + convex_measure_eq_lem_7126 w D' sc.T / (K * sc.ω.Λ) +
      (logPrimeSumDef_6 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + convex_measure_eq_lem_7126 w D' sc.T / (K * sc.ω.Λ) +
        (logPrimeSumDef_6 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (convex_measure_eq_lem_7126 w D' sc.T + (logPrimeSumDef_6 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact h_step_hyp_48708
  have h_eq_hyp_1326 := MatrixLinearNs1622.matrix_linear_prop_of_log_abs_lem_2 w sc.ω D' ν h_step_hyp_14930 h_ne_zero_hyp_698 h_prod_hyp_16 val_fld_5822 diff_on_diff_exists_lem_8 s h_sum_hyp_34 h_step_hyp_59286 hy hy0 matrix_linear_exists_lem_1318
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_step_hyp_43226]; linarith)
    (by have : (0 : ℝ) ≤ D'.PolynomialRingsNs1248 := Nat.cast_nonneg _; rw [h_step_hyp_43226]; linarith) hK0 h_step_hyp_55342 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have artin_galois_eq_lem_6832 : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => matrix_linear_mem_of_ideal_lem_42 v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := abs_le_lem_896 Y (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
  rw [convex_measure_eq_lem_500 Y, convex_measure_eq_lem_500 Y] at hip
  have h_eq_hyp_7928 := (abs_le.mp hip).1
  have h_step_hyp_2256 : norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * MvpolyPolyStruct30 := by
    refine (ArtinDedekindLSeries.ConvexMeasureNs1120.sum_le_lem_944 D' hp).trans ?_
    calc ∑ v, norm_integral_eq_of_measurable_lem (D'.z v) ≤ ∑ _v : Fin (k + 1), MvpolyPolyStruct30 := Finset.sum_le_sum fun v _ => h_le_hyp_776 v
      _ = ((k : ℝ) + 1) * MvpolyPolyStruct30 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h_step_hyp_56404 : √(4 * (D'.PolynomialRingsNs1248 : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_step_hyp_43226]; linarith) hK0.le :
      4 * (D'.PolynomialRingsNs1248 : ℝ) * K ≤ 8 * S * K)).trans h_step_hyp_52528
  set coreArithmeticDef_1150 := norm_integral_eq_of_measurable_lem Y with h_step_hyp_41294
  set h_step_hyp_52440 := norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) with h_step_hyp_15648
  set PolynomialRingsNs1206 := 2 * (t + 4 * t) + √(8 * S * K) with h_step_hyp_52820
  have h_le_hyp_80 : 0 ≤ coreArithmeticDef_1150 := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_9282 : 0 ≤ h_step_hyp_52440 := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_8754 : 0 ≤ PolynomialRingsNs1206 := by rw [h_step_hyp_52820]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have h_step_hyp_4904 : PolynomialRingsNs1206 ≤ 11 * t := by rw [h_step_hyp_52820]; linarith
  have schemes_curves_mem_lem_272 : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by linarith
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with h_eq_hyp_5796
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by
    rw [h_eq_hyp_5796]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h_le_hyp_11494) val_fld_2864.le) matrix_linear_exists_lem_1318.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 h_le_hyp_15186 h_le_hyp_80 (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_11494) matrix_linear_exists_lem_1318.le)))
      _ = 40 * W := by rw [h_eq_hyp_5796]; ring
  have h_le_hyp_7174 : MvpolyPolyStruct30 ≤ 10 * (k * σ') * sc.T := h_le_hyp_8064.trans (by gcongr)
  have h_step_hyp_38716 : η ≤ 5 * (k * σ') := h_le_hyp_12678.trans (by gcongr)
  have det_eq_lem_132 : t * (((k : ℝ) + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul h_coeff_eq_hyp_48 (by linarith) matrix_linear_exists_lem_1318.le (by positivity)
      have h_lt_hyp_2254 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left val_fld_5822 h_lt_hyp_2254
      linarith
    have a2 : ((k : ℝ) + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul schemes_curves_mem_lem_272 a1 (by
        have h1 := mul_nonneg h_ne_zero_hyp_1144 matrix_linear_exists_lem_1318.le; have h2 := mul_nonneg h_ne_zero_hyp_1144 val_fld_2864.le
        rw [h_step_hyp_44656]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (MvpolyPolyStruct30 + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 matrix_linear_exists_lem_1318.le
      _ = 32 * W := by rw [h_eq_hyp_5796]; ring
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) h_step_hyp_16530
  have h_le_hyp_13608 : t * coreArithmeticDef_1150 ≤ 4 * W := by
    calc t * coreArithmeticDef_1150 ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left h_le_hyp_15186 matrix_linear_exists_lem_1318.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right matrix_linear_le_lem_796 (mul_nonneg val_fld_2864.le matrix_linear_exists_lem_1318.le)
          rw [h_eq_hyp_5796]; linarith
  have h_le_hyp_1842 : (h_step_hyp_52440 + coreArithmeticDef_1150) * PolynomialRingsNs1206 ≤ 264 * W := by
    have a1 : h_step_hyp_52440 + coreArithmeticDef_1150 ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have mvpoly_poly_eq_lem_1986 : h_step_hyp_52440 ≤ (2 * k) * (10 * (k * σ') * sc.T) := h_step_hyp_2256.trans (mul_le_mul schemes_curves_mem_lem_272 h_le_hyp_7174 (by
        have h2 := mul_nonneg h_ne_zero_hyp_1144 val_fld_2864.le; rw [h_step_hyp_44656]; linarith) (by linarith))
      have polynomial_rings_eq_lem_4406 : coreArithmeticDef_1150 ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := h_le_hyp_15186.trans (by
        have := mul_le_mul_of_nonneg_right matrix_linear_le_lem_796 val_fld_2864.le
        linarith)
      linarith
    calc (h_step_hyp_52440 + coreArithmeticDef_1150) * PolynomialRingsNs1206 ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 h_step_hyp_4904 h_le_hyp_8754 (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) h_le_hyp_11494) val_fld_2864.le; linarith)
      _ = 264 * W := by rw [h_eq_hyp_5796]; ring
  have h_le_hyp_10968 : PolynomialRingsNs1206 ^ 2 / 2 ≤ 61 * W := by
    have a1 : PolynomialRingsNs1206 ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ h_le_hyp_8754 h_step_hyp_4904 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 matrix_linear_exists_lem_1318.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [h_eq_hyp_5796]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le matrix_linear_le_lem_796 val_fld_5822
      have := mul_le_mul_of_nonneg_right h1 matrix_linear_exists_lem_1318.le
      linarith
    linarith
  have h_lt_hyp_2168 : √(4 * (D'.PolynomialRingsNs1248 : ℝ) * K) * coreArithmeticDef_1150 ≤ 4 * W := by
    calc √(4 * (D'.PolynomialRingsNs1248 : ℝ) * K) * coreArithmeticDef_1150 ≤ t * coreArithmeticDef_1150 := mul_le_mul_of_nonneg_right h_step_hyp_56404 h_le_hyp_80
      _ ≤ 4 * W := h_le_hyp_13608
  have h_norm_le_hyp_174 : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, h_eq_hyp_5796]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have core_arithmetic_eq_lem_23628 : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left h_le_hyp_11818 core_arithmetic_exists_lem_758
      have h_abs_lt_hyp_28 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg h_le_hyp_11494 val_fld_2864.le) matrix_linear_exists_lem_1318.le
      have := mul_le_mul_of_nonneg_right h1 h_abs_lt_hyp_28
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have h_le_hyp_13530 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_11494) matrix_linear_exists_lem_1318.le
      have := mul_le_mul_of_nonneg_right a1 h_le_hyp_13530
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have h_step_hyp_12198 : 14 * ((k : ℝ) + 1) * coreArithmeticDef_1150 + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) / 2 := by
    have h_card_le_hyp_88 : 2 * Fintype.card Pl + Fintype.card h_step_hyp_49496 = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have h_le_hyp_10286 : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have h_step_hyp_19758 : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.prop_fld_278 α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
        have h4 := mul_le_mul h2 h3 val_fld_2864.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (h_le_hyp_13692.trans h_step_hyp_19758)
      exact h1.trans (h_step_hyp_55406 α)
    exact CoreArithmeticNs3742.log_le_lem_1088 prop_fld_1940 (by omega) (by omega) (by linarith) h_le_hyp_80 h_le_hyp_6188 (Nat.cast_nonneg _) h_le_hyp_10286
      (h_step_hyp_6686 s h_exp_le_hyp_142 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * coreArithmeticDef_1150 =
      4 * (((k : ℝ) + 1) * coreArithmeticDef_1150) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 := by rw [h_step_hyp_62146]; ring
  have e2 : coreArithmeticDef_1150 * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * coreArithmeticDef_1150) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 := by ring
  have matrix_linear_eq_lem_9940 : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * coreArithmeticDef_1150 := by ring
  have matrix_linear_eq_lem_662 : 14 * ((k : ℝ) + 1) * coreArithmeticDef_1150 = 14 * (((k : ℝ) + 1) * coreArithmeticDef_1150) := by ring
  have hdn := mul_le_mul_of_nonneg_left artin_galois_eq_lem_6832 h_le_hyp_80
  linarith [h_eq_hyp_1326, h_eq_hyp_7928, hdn, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hs1, det_eq_lem_132, h_le_hyp_1842, h_le_hyp_10968, h_lt_hyp_2168, h_norm_le_hyp_174, h_step_hyp_12198]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
