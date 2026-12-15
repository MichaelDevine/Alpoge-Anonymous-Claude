module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1452

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_lem_1084 (hT : IsTendstoEqPred20 sc) : 60 * √(sc.e * sc.T) ≤ tendstoDef sc 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_9872 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt val_fld_2864)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt val_fld_2864)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt val_fld_2864) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (h_le_hyp_9872.trans deriv_coeff_nat_deg_le_lem_6) hpos
  have h_le_hyp_4054 : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt val_fld_2864)]; norm_num
  unfold tendstoDef
  rw [h_le_hyp_4054, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem card_abs_le_of_zmod_lem_4 {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (b α)) {X : towerBound → ∀ α, ZMod (Q α)}
    (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) -
             ∑ α, sumIntegralDef sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have h_card_eq_hyp_30 := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (h_card_eq_hyp_30.1 α), (J α).mean _ (h_card_eq_hyp_30.1 α)⟩
  have log_sum_prod_exists_lem : ∀ α, (J' α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_card_eq_hyp_30.1 α), (J' α).mean _ (h_card_eq_hyp_30.1 α)⟩
  have hip : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) =
      ∑ α, tensorLiouvilleDef_126 ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    ConvexMeasureNs1524.sum_eq_lem_1202 h_card_eq_hyp_30.2 m1 log_sum_prod_exists_lem
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 (w := w) (J := J α) (J' := J' α)
    (hX := h_card_eq_hyp_30.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem convex_measure_eq_lem_4536 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) (c • a) = (c : ℝ) ^ 2 * sumIntegralDef n a a := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_measure_eq_lem_7202 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n a (c • a) = (c : ℝ) * sumIntegralDef n a a := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem card_eq_lem_188 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α))
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (c • p α)) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have h_step_hyp_13094 := abs_le.1 (card_abs_le_of_zmod_lem_4 J J hX)
  have h_step_hyp_13280 := abs_le.1 (card_abs_le_of_zmod_lem_4 J' J' hX)
  have h12 := abs_le.1 (card_abs_le_of_zmod_lem_4 J J' hX)
  simp only [convex_measure_eq_lem_4536, convex_measure_eq_lem_7202, ← Finset.mul_sum] at h_step_hyp_13280 h12
  set x := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X
  set z := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X
  set G := ∑ α, sumIntegralDef sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, mul_pow, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1146]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_13094.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrable_eq_of_measurable_lem_20 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg core_arithmetic_eq_zero_lem_46 hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem convex_measure_eq_of_integrable_lem_24 (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    sumIntegralDef n (a + b) c = sumIntegralDef n a c + sumIntegralDef n b c := by
  unfold sumIntegralDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem integrable_eq_lem_108 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n a b = sumIntegralDef n b a := by
  unfold sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrable_eq_lem_194 {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc Q a) (J' : w.ConvexMeasureNs1206 sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrable_eq_of_measurable_lem_20 (J.convex_measure_eq_lem_2594.1 m) (J'.convex_measure_eq_lem_2594.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem card_eq_lem_114 {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p' α))
    (val_fld_1388 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) ((p + p') α)) :
    MatrixLinearExpansionNs (add (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (val_fld_1388 α).toArtinGaloisNs814.toConvexMeasureNs1988) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have prop_fld_1970 := abs_le.1 (card_abs_le_of_zmod_lem_4 J J hX)
  have h_ne_zero_hyp_1932 := abs_le.1 (card_abs_le_of_zmod_lem_4 J' J' hX)
  have hab := abs_le.1 (card_abs_le_of_zmod_lem_4 J J' hX)
  have hss := abs_le.1 (card_abs_le_of_zmod_lem_4 val_fld_1388 val_fld_1388 hX)
  have hsa := abs_le.1 (card_abs_le_of_zmod_lem_4 val_fld_1388 J hX)
  have finrank_le_lem_260 := abs_le.1 (card_abs_le_of_zmod_lem_4 val_fld_1388 J' hX)
  have e1 : ∑ α, sumIntegralDef sc.n ((p + p') α) ((p + p') α) =
      ∑ α, sumIntegralDef sc.n ((p + p') α) (p α) + ∑ α, sumIntegralDef sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integrable_eq_lem_108, integrable_eq_lem_108 sc.n _ (p α), integrable_eq_lem_108 sc.n _ (p' α)]
    exact convex_measure_eq_of_integrable_lem_24 sc.n (integrable_eq_lem_194 (J α) (val_fld_1388 α)) (integrable_eq_lem_194 (J' α) (val_fld_1388 α))
  have e2 : ∑ α, sumIntegralDef sc.n ((p + p') α) (p α) =
      ∑ α, sumIntegralDef sc.n (p α) (p α) + ∑ α, sumIntegralDef sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integrable_eq_lem_108 sc.n (p α) (p' α)]
    exact convex_measure_eq_of_integrable_lem_24 sc.n (integrable_eq_lem_194 (J α) (J α)) (integrable_eq_lem_194 (J' α) (J α))
  have matrix_linear_eq_lem_9940 : ∑ α, sumIntegralDef sc.n ((p + p') α) (p' α) =
      ∑ α, sumIntegralDef sc.n (p α) (p' α) + ∑ α, sumIntegralDef sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact convex_measure_eq_of_integrable_lem_24 sc.n (integrable_eq_lem_194 (J α) (J' α)) (integrable_eq_lem_194 (J' α) (J' α))
  set x := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X
  set y := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X
  set z := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (val_fld_1388 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have prod_prop_lem := convex_measure_le_lem_3684 z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [abs_le_lem_16, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem card_eq_lem_636 {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ))
    (h_eq_hyp_4572 : ∀ α, MatrixLinearExpansionNs (card_prop_lem_8 θ (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (J' α).toArtinGaloisNs814.toConvexMeasureNs1988 E) :
    MatrixLinearExpansionNs (card_prop_lem_8 θ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have h_card_eq_hyp_30 := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  rw [convex_measure_eq_lem_3404 θ _ X hX]
  set u : σ → w.A.M.F := fun α => (card_prop_lem_8 θ (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(card_prop_lem_8 θ (J α).toArtinGaloisNs814.toConvexMeasureNs1988).fix _ (h_card_eq_hyp_30.1 α), (card_prop_lem_8 θ (J α).toArtinGaloisNs814.toConvexMeasureNs1988).mean _ (h_card_eq_hyp_30.1 α)⟩
  have mv : ∀ α, v α ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (h_card_eq_hyp_30.1 α), (J' α).mean _ (h_card_eq_hyp_30.1 α)⟩
  have h_step_hyp_24928 := ConvexMeasureNs1524.sum_eq_lem_1202 h_card_eq_hyp_30.2 mu mu
  have h_eq_hyp_9068 := ConvexMeasureNs1524.sum_eq_lem_1202 h_card_eq_hyp_30.2 mv mv
  have huv := ConvexMeasureNs1524.sum_eq_lem_1202 h_card_eq_hyp_30.2 mu mv
  have artin_galois_eq_lem_548 : ∀ α, dist (u α) (v α) ≤ E := fun α => h_eq_hyp_4572 α _ (h_card_eq_hyp_30.1 α)
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, h_step_hyp_24928, h_eq_hyp_9068, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, tensorLiouvilleDef_126 (u α) (u α) + tensorLiouvilleDef_126 (v α) (v α) - 2 * tensorLiouvilleDef_126 (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, ← abs_le_lem_16]
      exact pow_le_pow_left₀ dist_nonneg (artin_galois_eq_lem_548 α) 2
    calc ∑ α, tensorLiouvilleDef_126 (u α) (u α) + ∑ α, tensorLiouvilleDef_126 (v α) (v α) - 2 * ∑ α, tensorLiouvilleDef_126 (u α) (v α)
        = ∑ α, (tensorLiouvilleDef_126 (u α) (u α) + tensorLiouvilleDef_126 (v α) (v α) - 2 * tensorLiouvilleDef_126 (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem log_le_lem_1274 {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (h_le_hyp_15048 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {h_step_hyp_34288 : ℕ} (h_le_hyp_7286 : 1 ≤ h_step_hyp_34288) (hQa : Real.log h_step_hyp_34288 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (h_step_hyp_34288 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5458 : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have h_le_hyp_4022 : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) val_fld_5458)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_le_hyp_15048
  have polynomial_rings_eq_lem_774 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have norm_le_lem_540 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans polynomial_rings_eq_lem_774)
  have h_mem_hyp_2086 : 0 < q' := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_log_hyp_282 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) polynomial_rings_eq_lem_774
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have h_log_eq_hyp_6 : Real.log q' ≤ lo + 1 := by
    have h_step_hyp_2120 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log polynomial_rings_eq_lem_1442 this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (h_step_hyp_34288 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have h_mem_hyp_1064 : 0 < T ^ c₀ := pow_pos val_fld_2864 _
  have val_fld_1524 : 0 ≤ (h_step_hyp_34288 : ℝ) * T ^ 4 := by positivity
  have h_ne_zero_hyp_1368 : 0 < A := by have := mul_pos polynomial_rings_eq_lem_1442 h_mem_hyp_1064; linarith
  have schemes_curves_mem_lem_272 : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have core_arithmetic_eq_lem_1694 : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have h_step_hyp_9322 : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442] at schemes_curves_mem_lem_272; linarith
  have h_le_hyp_5894 : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left core_arithmetic_eq_lem_1694 polynomial_rings_eq_lem_1442
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt polynomial_rings_eq_lem_1442)] at this; linarith
  refine ⟨q', q' * k, h_mem_hyp_2086, dvd_mul_right _ _, h_log_hyp_282, h_log_eq_hyp_6, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos polynomial_rings_eq_lem_1442 h_mem_hyp_1064; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le h_ne_zero_hyp_1368 h_step_hyp_9322
    rw [Real.log_le_iff_le_exp hpos]
    have h_lt_hyp_1370 : (0 : ℝ) < h_step_hyp_34288 := by exact_mod_cast h_le_hyp_7286
    have h_log_exp_le_hyp_6 : (h_step_hyp_34288 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log h_lt_hyp_1370]; exact Real.exp_le_exp.2 hQa
    have mvpoly_poly_eq_lem_1986 : (h_step_hyp_34288 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [deriv_coeff_nat_deg_le_lem_6 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right h_log_exp_le_hyp_6 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have polynomial_rings_eq_lem_4406 : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [deriv_coeff_nat_deg_le_lem_6 c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have polynomial_rings_eq_lem_3516 : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have polynomial_rings_exists_lem_690 : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have core_arithmetic_le_lem_4402 : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log val_fld_2864]
    rw [core_arithmetic_le_lem_4402]
    have h_step_hyp_4904 : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right val_fld_5458 h_step_hyp_4904]


theorem log_le_lem_140 {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end ArtinDedekindLSeries.ConvexMeasureNs1452
