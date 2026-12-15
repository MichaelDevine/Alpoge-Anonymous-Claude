module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.ArtinGaloisNs720ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

theorem convex_measure_le_lem_2784 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070) (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * tendstoDef sc 2 * CoreArithmeticNs1070 ≤ convexMeasureDef_656 sc ^ 2 / 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have e2 : tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold tendstoDef; norm_num
  have matrix_linear_eq_lem_12938 : convexMeasureDef_656 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold convexMeasureDef_656 tendstoDef
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num [ha])
  have hmul : tendstoDef sc 2 * CoreArithmeticNs1070 ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add val_fld_2864]
    exact mul_le_mul_of_nonneg_left h_le_hyp_10760 (by positivity)
  have h_sum_mem_hyp_106 : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add val_fld_2864]; ring_nf
  have h_step_hyp_35408 : 0 ≤ sc.T ^ a := by positivity
  rw [matrix_linear_eq_lem_12938, hsplit]
  have hk := mul_le_mul_of_nonneg_left (h_sum_mem_hyp_106.trans hb) h_step_hyp_35408
  calc 1 / sc.T + 20 * tendstoDef sc 2 * CoreArithmeticNs1070 = 1 / sc.T + 20 * (tendstoDef sc 2 * CoreArithmeticNs1070) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_log_card_lem_46 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070)
    (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, sumIntegralDef sc.n (p α) (p α) ≤ CoreArithmeticNs1070 ^ 2) (h_step_hyp_37728 : ∀ α, sumIntegralDef sc.n (p' α) (p' α) ≤ CoreArithmeticNs1070 ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (h_step_hyp_12884 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_step_hyp_14018 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p' α)))
    (v : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (core_arithmetic_eq_lem_15176 : ArtinGaloisMemNs2 sc p v lo U δ)
    (h_eq_hyp_8526 : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_step_hyp_50404 : ∀ α, ZmodLogZmodStruct w sc (D α) (p' α)} (h_step_hyp_28172 : ∀ α, AbsZmodStruct2 (h_step_hyp_50404 α))
    (hle : Le IsZmodZmodEqPred20 v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988) (δ' * √(Fintype.card σ))) (absDef_164 : TensorLiouvilleNs16 v S Λ e₀)
    {h_step_hyp_56660 : ∀ α, ZmodLogZmodStruct w sc (q' α) (p α)} (h_step_hyp_40630 : ∀ α, AbsZmodStruct2 (h_step_hyp_56660 α)) :
    ArtinGaloisMemNs2 sc p (core_arithmetic_prop_of_inj_lem 1 q' v) lo (U - 10 * Real.log sc.T) (δ + convexMeasureDef_656 sc) ∧
      ∀ X : towerBound → ∀ α, ZMod (q' α), MatrixLinearNs1134 X →
        dist ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_56660 α).toConvexMeasureNs1988).Y X) ^ 2 ≤
          (√(∑ α, sumIntegralDef sc.n (p' α) (p' α)) +
              ((δ' + convexMeasureDef_656 sc) * √(Fintype.card σ) + e₀ +
                Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, sumIntegralDef sc.n (p α) (p α) + 20 * (δ + convexMeasureDef_656 sc) * Fintype.card σ * CoreArithmeticNs1070 := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := h_step_hyp_12884 α
    have h2 := h_step_hyp_14018 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1524
    linarith
  have h_not_hyp_54 : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : ArtinGaloisMemNs2 sc p (core_arithmetic_prop_of_inj_lem 1 q' v) lo (U - 10 * Real.log sc.T) (δ + tendstoDef sc 2) :=
    convex_measure_prop_of_log_card_lem_54 hT hσ hU h_step_hyp_25678 h_mem_hyp_3974 v h_not_hyp_54 core_arithmetic_eq_lem_15176
  have h_le_hyp_4706 : tendstoDef sc 2 ≤ convexMeasureDef_656 sc := by
    unfold convexMeasureDef_656 tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hA2 : ArtinGaloisMemNs2 sc p (core_arithmetic_prop_of_inj_lem 1 q' v) lo (U - 10 * Real.log sc.T) (δ + convexMeasureDef_656 sc) := by
    intro Q' _ h1 h2 J
    exact polynomial_rings_prop_lem_1776 (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := ArtinGaloisNs720.convex_measure_prop_of_card_zmod_lem_54 hT hσ h_le_hyp_4398 h_le_hyp_10760 h_step_hyp_37728 h_step_hyp_12884 h_step_hyp_14018 v h_eq_hyp_8526 h_step_hyp_28172 hle absDef_164 hX
  have h_step_hyp_47216 : ∀ X : towerBound → ∀ α, ZMod (q' α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => ArtinGaloisNs720.convex_measure_le_of_zmod_lem_68 v h_eq_hyp_8526 hX
  have h_le_hyp_12102 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := h_step_hyp_25678 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1524
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have h_log_le_hyp_356 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have MatrixLinearNs904 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_log_le_hyp_356 α).1
  have hip := convex_measure_prop_of_log_card_lem_10 hT hσ h_le_hyp_4398 h_le_hyp_10760 hgp hgp (core_arithmetic_prop_of_inj_lem 1 q' v) hA1 h_step_hyp_47216 h_le_hyp_12102 hQl h_step_hyp_55370 MatrixLinearNs904 MatrixLinearNs904 h_step_hyp_40630 hX
  have hXs := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (h_step_hyp_56660 α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(h_step_hyp_56660 α).toConvexMeasureNs1988.fix _ (hXs.1 α), (h_step_hyp_56660 α).toConvexMeasureNs1988.mean _ (hXs.1 α)⟩
  have hZ2 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_56660 α).toConvexMeasureNs1988).Y X) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((h_step_hyp_56660 α).Y fun o => X o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 hXs.2 mZ mZ
  have h_step_hyp_26140 : ∀ α, norm_integral_eq_of_measurable_lem ((h_step_hyp_56660 α).Y fun o => X o α) ^ 2 ≤ sumIntegralDef sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (h_step_hyp_40630 α).finrank_abs_zmod_eq_lem _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have IsConvexMeasureExistsPred82 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_56660 α).toConvexMeasureNs1988).Y X) ^ 2 ≤
      ∑ α, sumIntegralDef sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => h_step_hyp_26140 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_4688 := ArtinGaloisNs720.convex_measure_le_lem_2784 hT h_le_hyp_4398 h_le_hyp_10760
  have val_fld_4070 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt val_fld_4070
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * tendstoDef sc 2 * CoreArithmeticNs1070 * Fintype.card σ ≤
      convexMeasureDef_656 sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right h_eq_hyp_4688 val_fld_4070
    linarith
  have hd := CoreArithmeticNs3666.abs_le_lem_16 ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_56660 α).toConvexMeasureNs1988).Y X)
  have ha0 := convex_measure_eq_zero_lem_728 ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X)
  set a := norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X) with ha
  set A' := √(∑ α, sumIntegralDef sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + convexMeasureDef_656 sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := convexMeasureDef_656 sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ convexMeasureDef_656 sc := by unfold convexMeasureDef_656 tendstoDef; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have combinatoricsGraphDef_90 : 0 ≤ A' + d₀ := ha0.trans hn
  have core_arithmetic_eq_lem_23628 : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg combinatoricsGraphDef_90 hs0]
  have h7 : s ^ 2 = convexMeasureDef_656 sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have h_dvd_hyp_98 : (δ' + convexMeasureDef_656 sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [h_dvd_hyp_98]
  rw [hd]
  linarith [h2, IsConvexMeasureExistsPred82, hip, h5, core_arithmetic_eq_lem_23628, h7]

end ArtinDedekindLSeries.ConvexMeasureNs1482
