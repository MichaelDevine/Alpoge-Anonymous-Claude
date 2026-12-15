module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1374MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs614ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1360ConvexMeasureLog
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.ConvexMeasureNs1948ZmodZmod182
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs162

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)), MatrixLinearNs1134 (fun o => (X o, D o)) →
        dist ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
          ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y fun o => zmodDef_64 (X o) (D o)) ≤
          ConvexMeasureNs1482.tendstoDef sc 3) →
      PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := ConvexMeasureNs1374.matrix_linear_eq_zero_lem_1342 hH
  obtain ⟨C₃, c₃, h_eq_hyp_1912⟩ := ConvexMeasureNs1360.convex_measure_prop_of_log_lem_10
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q _ h_step_hyp_9322 h_le_hyp_5894 J hyp
  classical
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_hyp_55402 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (h_step_hyp_48100.trans hE.polynomial_rings_exists_lem_300.1)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  by_cases hX : ∃ X : towerBound → MatrixLinearNs2330 𝓔 N, MatrixLinearNs1134 X
  swap
  · simp only [PolynomialRingsNs52.coreArithmeticDef_414, dif_neg hX]
    exact h_le_hyp_5278
  obtain ⟨X₀, h_step_hyp_40824⟩ := hX
  have h_lt_hyp_398 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have val_fld_5610 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.card_le_lem_534]
  have h_ne_zero_hyp_2010 : 0 < sc.T ^ 10 := pow_pos val_fld_2864 10
  have h_step_hyp_44056 : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h_lt_hyp_398
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.convex_measure_le_lem_1188
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos val_fld_2864 (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, h_step_hyp_1254⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_ne_zero_hyp_2010]
    linarith
  have h_le_hyp_10548 : 1 ≤ N₁ := by
    rw [h_step_hyp_1254]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have h_le_hyp_10882 : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← h_step_hyp_1254, le_div_iff₀ h_ne_zero_hyp_2010] at h
    exact h
  have h_le_hyp_1248 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← h_step_hyp_1254] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_le_hyp_10548
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ h_ne_zero_hyp_2010] at h3
    linarith
  obtain ⟨D, h_step_hyp_36800, h_le_hyp_12454⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs1586 κ m → ZMod N₁) h_step_hyp_40824.1
  have hXD : MatrixLinearNs1134 (fun o => (X₀ o, D o)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_40824, h_step_hyp_36800, h_le_hyp_12454.symm⟩
  have hf : Function.Bijective (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) => (zmodDef_64 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((ConvexMeasureNs234.ConvexMeasureNs1948.convex_measure_eq_of_bij_zmod_lem 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (ConvexMeasureNs234.ConvexMeasureNs1948.convex_measure_eq_of_bij_zmod_lem 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have h_det_hyp_82 : MatrixLinearNs1134 (fun o => zmodDef_64 (X₀ o) (D o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := (fun o => zmodDef_64 (X₀ o) (D o))) (E' := D) (MatrixLinearNs1134.comp hXD (matrix_linear_eq_of_bij_lem hf))
  have h_step_hyp_32570 : dist ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := hyp N₁ h_le_hyp_10882 X₀ D hXD
  have hu0 : ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀).integrable_integral_eq_of_tendsto_lem = 0 := (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).mean X₀ h_step_hyp_40824
  have h_step_hyp_11858 : ConvexMeasureConeNs2 X₀ ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) := (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).fix X₀ h_step_hyp_40824
  have h_step_hyp_7524 : tensorLiouvilleDef_126 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) ≤ ConvexMeasureNs1482.tendstoDef sc 4 * norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910
      Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J N₁ h_le_hyp_10882 h_le_hyp_1248 X₀ D hXD _ hu0 h_step_hyp_11858
  have hnx : norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_eq_hyp_1912 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 Q h_le_hyp_5894 J _ h_det_hyp_82
  have hsq : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ^ 2 ≤ tensorLiouvilleDef_126 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) := ConvexMeasureNs614.convex_measure_le_lem_1778 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) _ h_det_hyp_82
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) = norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) := by
    rw [← PolynomialRingsNs52.matrix_linear_exists_lem_1344 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) X₀ h_step_hyp_40824, ← PolynomialRingsNs52.matrix_linear_exists_lem_1344 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (fun o => zmodDef_64 (X₀ o) (D o)) h_det_hyp_82]
  rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (fun o => zmodDef_64 (X₀ o) (D o)) h_det_hyp_82]
  have abs_sum_le_lem_246 : 0 ≤ norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) := dist_nonneg
  have h_step_hyp_62574 : tensorLiouvilleDef_126 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ≤ norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) * norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) := (abs_le.1 (abs_le_lem_606 _ _)).2
  have hvx : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ≤ norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le abs_sum_le_lem_246 with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, h_step_hyp_62574]) h
  have hsub := (abs_le.1 (abs_le_lem_896 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀))).2
  have hdist : dist ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X₀) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    rw [dist_comm]
    exact h_step_hyp_32570
  have h_eq_hyp_1326 : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ^ 2 ≤ ConvexMeasureNs1482.tendstoDef sc 4 * norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) + norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) * ConvexMeasureNs1482.tendstoDef sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [h_eq_hyp_2426] at h_step_hyp_7524
    linarith
  have h_eq_hyp_1590 : ConvexMeasureNs1482.tendstoDef sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h_lt_hyp_2108 : ConvexMeasureNs1482.tendstoDef sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h_step_hyp_31998 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have complex_analytic_lt_lem_12 : ConvexMeasureNs1482.tendstoDef sc 3 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    rw [h_eq_hyp_1590, h_lt_hyp_2108]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_14922 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_5034 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := Real.rpow_nonneg val_fld_2864.le _
  have h_mem_hyp_2734 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have hb : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ^ 2 ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : ConvexMeasureNs1482.tendstoDef sc 4 * norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => zmodDef_64 (X₀ o) (D o))) ≤ ConvexMeasureNs1482.tendstoDef sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) h_le_hyp_5034
    have h2 : norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => zmodDef_64 (X₀ o) (D o))) * ConvexMeasureNs1482.tendstoDef sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 4 :=
      mul_le_mul hnx complex_analytic_lt_lem_12 h_le_hyp_14922 h_mem_hyp_2734
    linarith
  have h_eq_hyp_322 : 2 * ConvexMeasureNs1482.tendstoDef sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 ^ 2 := by
    rw [h_lt_hyp_2108, h_step_hyp_31998]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.polynomial_rings_exists_lem_300.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add val_fld_2864 _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg val_fld_2864.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero h_le_hyp_5278 (hb.trans h_eq_hyp_322)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs162
