module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart25

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

open AnalyticZeroFree.WittSubspaceNs8 MeasureTheory

private def IsConvexMeasureLtPred30 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < IsCardLtPred16 B c y then 1 else 0

private def convexMeasureDef_178 (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A a) d (μ / w) - IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (μ / w)) / μ

private def expDef_20 (g : CoreArithmeticNs2422) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def sumDef_60 (g : CoreArithmeticNs2422) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.absDef_114 i).indicator (fun x => expDef_20 g B A w a d i / x) μ

private theorem measurable_card_lt_lem (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => IsCardLtPred16 B c μ := by
  intro μ μ' h
  unfold IsCardLtPred16
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (convex_measure_le_lem_1896 B i h)⟩

private theorem convex_measure_eq_of_measurable_lem_12 (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => IsConvexMeasureLtPred30 B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => IsCardLtPred16 B c (μ / w) :=
    fun x y hxy => measurable_card_lt_lem B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold IsConvexMeasureLtPred30
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem sum_le_lem_776 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ IsConvexMeasureLtPred30 B c d y ∧ IsConvexMeasureLtPred30 B c d y ≤ 1 := by
  unfold IsConvexMeasureLtPred30
  split_ifs <;> norm_num

private theorem sum_le_lem_788 (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, IsConvexMeasureLtPred30 B c d y ≤ IsCardLtPred16 B c y := by
  unfold IsConvexMeasureLtPred30
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < IsCardLtPred16 B c y) ⊆ Finset.range (IsCardLtPred16 B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrable_prop_lem {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (convexMeasureDef_178 B A j u w a d) := by
  unfold convexMeasureDef_178
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A a) d (μ / w) - IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (μ / w)) / μ :=
    ((convex_measure_eq_of_measurable_lem_12 B _ d hw).sub (convex_measure_eq_of_measurable_lem_12 B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := sum_le_lem_776 B (IsAbsSumLePred4 B A a) d (μ / w)
    have h2 := sum_le_lem_776 B (IsAbsSumLePred4 B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A a) d (μ / w) - IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem integrable_exp_lt_lem (g : CoreArithmeticNs2422) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.val_fld_5168 (Real.exp_pos _)

private theorem integrable_eq_lem_152 (g : CoreArithmeticNs2422) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.absDef_114 i) := by
  have hp := integrable_exp_lt_lem g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurable_exp_eq_lem_6 (g : CoreArithmeticNs2422) (i : ℕ) : MeasurableSet (g.absDef_114 i) := measurableSet_Ioc

private theorem integrable_eq_lem_232 (g : CoreArithmeticNs2422) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.absDef_114 i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurable_exp_eq_lem_6 g i)).2 (integrable_eq_lem_152 g i c)

private theorem integrable_prop_lem_4 (g : CoreArithmeticNs2422) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (sumDef_60 g B A w L I a d) := by
  unfold sumDef_60
  exact integrable_finsetSum _ fun i _ => integrable_eq_lem_232 g i _

private theorem abs_eq_lem_1242 (g : CoreArithmeticNs2422) (i : ℕ) (c : ℝ) :
    ∫ x in g.absDef_114 i, c / x = c * g.η := by
  have hp := integrable_exp_lt_lem g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.val_fld_6058])) g.val_fld_5168.le
  unfold CoreArithmeticNs2422.absDef_114
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.val_fld_5168.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem sum_integral_mem_lem_38 (g : CoreArithmeticNs2422) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), sumDef_60 g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, expDef_20 g B A w a d i * g.η := by
  unfold sumDef_60
  rw [integral_finsetSum _ fun i _ => (integrable_eq_lem_232 g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.absDef_114 i ⊆ Set.Ioi 0 := fun x hx => lt_trans (integrable_exp_lt_lem g i) hx.1
  rw [setIntegral_indicator (measurable_exp_eq_lem_6 g i), Set.inter_eq_right.2 hsub, abs_eq_lem_1242]

private theorem exp_sum_mem_lem (g : CoreArithmeticNs2422) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (h_step_hyp_15964 : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, expDef_20 g B A w a d i =
      IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, h_step_hyp_15964 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold expDef_20
    push_cast
    ring

private theorem sum_le_lem_1088 (g : CoreArithmeticNs2422) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (h_step_hyp_15964 : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, expDef_20 g B A w a d i ≤ (convexMeasureDef_900 B : ℝ) / 8 + 3 := by
  simp_rw [exp_sum_mem_lem g B A w a _ h_step_hyp_15964]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (integrable_exp_lt_lem g L) hw
  have hc : 0 ≤ IsAbsSumLePred4 B A (a + 1) := by
    unfold IsAbsSumLePred4 logDef_4
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold convexMeasureDef_900; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(sum_le_lem_776 B (IsAbsSumLePred4 B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ IsCardLtPred16 B (IsAbsSumLePred4 B A (a + 1)) y := sum_le_lem_788 _ _ _ _
    _ ≤ artinGaloisDef_40 B (IsAbsSumLePred4 B A (a + 1)) y := by
        unfold artinGaloisDef_40
        exact_mod_cast le_max_right _ _
    _ ≤ _ := discr_log_abs_le_lem_54 hc hy

private theorem log_sum_integral_le_lem {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (h_step_hyp_53842 : j ≤ u) (hw : 0 < w)
    (h_exists_hyp_116 : convexMeasureDef_900 B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), convexMeasureDef_178 B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_prop_lem (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), convexMeasureDef_178 B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, convexMeasureDef_178 B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj h_step_hyp_53842
  have supp_coeff_le_of_mvpoly_poly_lem_80 : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 supp_coeff_le_of_mvpoly_poly_lem_80).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [convexMeasureDef_178, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have h_finrank_sum_mem_hyp : ∀ d, ∑ a ∈ Finset.range A, (IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A a) d (μ / w) -
              IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A (a + 1)) d (μ / w)) =
              IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A 0) d (μ / w) - IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A a) d (μ / w)) A
          simp_rw [h_finrank_sum_mem_hyp]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, IsConvexMeasureLtPred30 B (IsAbsSumLePred4 B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(sum_le_lem_776 B (IsAbsSumLePred4 B A A) d (μ / w)).1]
            _ ≤ IsCardLtPred16 B (IsAbsSumLePred4 B A 0) (μ / w) := sum_le_lem_788 _ _ _ _
            _ ≤ (convexMeasureDef_900 B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast h_exists_hyp_116
        · simp [convexMeasureDef_178, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le h_step_hyp_53842]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}

def IsIntegralLePred4 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ : ℝ) -
      ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) d μ : ℝ)) ^ 2 / μ

private theorem exp_integral_le_lem_22 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    IsIntegralLePred4 hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), convexMeasureDef_178 (convexMeasureDef_534 m) (2 ^ h) (g.convexMeasureDef_266 L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), sumDef_60 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.convexMeasureDef_266 L := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have h_step_hyp_29964 := hT.submodule_exists_lem_2 α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [h_step_hyp_29964.1]) hT.sqrt_lt_lem_10
  have h1 := integrable_prop_lem (B := convexMeasureDef_534 m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_prop_lem_4 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases h_log_height_le_hyp_6 : μ ≤ g.convexMeasureDef_266 L
    · rw [core_arithmetic_eq_lem_11090 hR hT hE α a d hμ0 h_log_height_le_hyp_6]
      have hf : convexMeasureDef_178 (convexMeasureDef_534 m) (2 ^ h) (g.convexMeasureDef_266 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 h_log_height_le_hyp_6 h'.1) _
      have ht : sumDef_60 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold sumDef_60
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have h_eq_hyp_4546 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.convexMeasureDef_266 L ≤ g.β * Real.exp (i * g.η) := by
          unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast h_eq_hyp_4546) g.val_fld_6058.le)) g.val_fld_5168.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 h_log_height_le_hyp_6)
      simp [hf, ht]
    · have h_lt_hyp_878 : g.convexMeasureDef_266 L < μ := lt_of_not_ge h_log_height_le_hyp_6
      refine (div_le_div_of_nonneg_right (exp_le_lem_428 hR hT hE α a hd h_lt_hyp_878) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold convexMeasureDef_178 IsConvexMeasureLtPred30
        by_cases h_ne_zero_hyp_122 : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.convexMeasureDef_266 L) _ from ⟨h_lt_hyp_878, h_ne_zero_hyp_122⟩)]
          simp [h_ne_zero_hyp_122]
        · rw [Set.indicator_of_notMem (fun h' => h_ne_zero_hyp_122 h'.2)]
          simp [h_ne_zero_hyp_122]
      · unfold sumDef_60
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h_step_hyp_31552 : μ ∈ g.absDef_114 i
        · rw [Set.indicator_of_mem h_step_hyp_31552, Set.indicator_of_mem h_step_hyp_31552, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem h_step_hyp_31552, Set.indicator_of_notMem h_step_hyp_31552, zero_mul, zero_div]

theorem log_sum_le_lem_18 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), IsIntegralLePred4 hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.convexMeasureDef_266 L := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have h_step_hyp_29964 := hT.submodule_exists_lem_2 α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [h_step_hyp_29964.1]) hT.sqrt_lt_lem_10
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have h_eq_hyp_4118 := hE.1 α hα
  have h_le_hyp_7274 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h_le_hyp_7274
  have h_exists_hyp_116 : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by
    unfold convexMeasureDef_900 convexMeasureDef_534
    omega
  have h_step_hyp_15964 : L ≤ iA α := (hT.tiles α hα).1
  have h_le_hyp_952 : g.convexMeasureDef_266 L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.prop_fld_1486
  have h_step_hyp_53842 : g.convexMeasureDef_266 L ≤ g.β * Real.exp (iA α * g.η) := by
    have h_step_hyp_52878 := h_eq_hyp_4118.2.2.1
    nlinarith
  have h_sum_le_hyp_102 : 0 < (m : ℝ) * wd / g.convexMeasureDef_266 L := div_pos (by positivity) hj
  have diff_on_diff_exists_lem_8 : Real.log (g.β * Real.exp (iA α * g.η) / g.convexMeasureDef_266 L) ≤
      Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.prop_fld_1322
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := h_eq_hyp_4118.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.convexMeasureDef_266 L ≤ (m : ℝ) * wd / g.convexMeasureDef_266 L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj h_step_hyp_53842) hj) hle
      _ = _ := by rw [Real.log_mul h_sum_le_hyp_102.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h_eq_hyp_6100 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      convexMeasureDef_178 (convexMeasureDef_534 m) (2 ^ h) (g.convexMeasureDef_266 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      convexMeasureDef_178 (convexMeasureDef_534 m) (2 ^ h) (g.convexMeasureDef_266 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (log_sum_integral_le_lem hj h_step_hyp_53842 hw h_exists_hyp_116 _).trans
      (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _))
  have h_mem_hyp_2252 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      sumDef_60 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have matrix_linear_le_lem_796 : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        sumDef_60 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [sum_integral_mem_lem_38, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.val_fld_6058.le
      refine (sum_le_lem_1088 g _ _ hw _ _ h_step_hyp_15964).trans ?_
      have : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by exact_mod_cast h_exists_hyp_116
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => matrix_linear_le_lem_796 a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), convexMeasureDef_178 (convexMeasureDef_534 m) (2 ^ h) (g.convexMeasureDef_266 L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), sumDef_60 g (convexMeasureDef_534 m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          exp_integral_le_lem_22 hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add h_eq_hyp_6100 h_mem_hyp_2252

end

end AnalyticZeroFree
