module

public import Proofs.ConvexMeasure.ConvexMeasureNs914SqrtEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_le_of_measurable_tendsto_lem {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (IsMvpolyPolyCardExistsPred10 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' IsMvpolyPolyCardExistsPred10.frequently

theorem integral_le_lem_80 (x y : FilteredRingGrading L) :
    ∫⁻ a, ENNReal.ofReal (convexMeasureDef_34 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(mass_2 L) * integralDef_40 x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_142 x y) (.of_forall fun a => convex_measure_le_lem_3026 _ _)]
  exact ENNReal.ofReal_le_ofReal (integrable_integral_le_lem_10 x y)

theorem convex_measure_eq_lem_5616 {x y : ℕ → FilteredRingGrading L} (h : Summable fun n => integralDef_40 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => convexMeasureDef_34 ((x n).step a) ((y n).step a) := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ n, Measurable fun a => ENNReal.ofReal (convexMeasureDef_34 ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_abs_integral_eq_lem _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (convexMeasureDef_34 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_exp_eq_of_cont_lem_2 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_le_lem_80 (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (sqrt_eq_zero_lem_4 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum measurable_exp_eq_of_cont_lem_2) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (convex_measure_le_lem_3026 _ _)] using ENNReal.summable_toReal ha.ne

theorem tendsto_eq_lem_116 {x : ℕ → FilteredRingGrading L} {y : FilteredRingGrading L} (h : Tendsto (fun n => integralDef_40 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => integralDef_40 (x (k n)) y :=
    .of_nonneg_of_le (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (convex_measure_eq_lem_5616 (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_exists_lem_6 {s : ℕ → L} (h : Summable fun n => convexMeasureDef_34 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0) := by
  let := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  have matrix_linear_le_lem_666 : CauchySeq s := cauchySeq_of_summable_dist h
  exact tendsto_eq_lem_416 s (Metric.cauchySeq_iff.1 matrix_linear_le_lem_666)

theorem tendsto_mem_lem_2 {u : ℕ → FilteredRingGrading L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    convex_measure_le_of_tendsto_lem_22 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have h_step_hyp_19160 : Antitone fun a => val (y a) := fun a b h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (anti h)
    filter_upwards [h, h_step_hyp_19160.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using ConvexMeasureNs2062.convex_measure_le_lem_2072 (below a ha b hb)
    exact convex_measure_le_lem_460 (above a ha) le ▸ hs a ha

theorem abs_integral_le_lem_2 (x : FilteredRingGrading L) : ∫⁻ t in Ioi (0:ℝ), x.schemes_curves_eq_lem_2 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.schemes_curves_eq_lem_2 (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (measurable_prod_mem_lem x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem integral_le_lem_28 (x : FilteredRingGrading L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (abs_integral_le_lem_2 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← convex_measure_eq_lem_1800, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem integral_le_lem_128 (x : FilteredRingGrading L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (mass_2 L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (abs_integral_le_lem_2 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← integrable_integral_lt_lem_4, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_eq_lem_292 {s : ℕ → L} {b : L} (h : Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_le_lem_772 _ _) h)

theorem convex_measure_eq_zero_of_integrable_lem {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem convex_measure_prop_of_tendsto_integral_lem {u : ℕ → FilteredRingGrading L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) (y a)) atTop (𝓝 0)) (IsMvpolyPolyCardExistsPred10 : ∀ n, ∫ s, s ^ 2 ∂(u n).schemes_curves_eq_lem_2 ≤ B) :
    ConvexMeasureRingNs y := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun coreArithmeticDef_2634 g₀ le => ⟨(measurable_id'.mul coreArithmeticDef_2634).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (measurable_exp_eq_of_cont_lem_2 anti) (fun _ => CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) <| integral_le_of_measurable_tendsto_lem
      (fun n => measurable_id'.mul (measurable_exp_eq_of_cont_lem_2 (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_eq_lem_292 ht).const_mul t))
      (.of_forall fun n => (integral_le_lem_28 (u n)).trans (ENNReal.ofReal_le_ofReal (IsMvpolyPolyCardExistsPred10 n)))
  have neg : IntegrableOn (fun t => t * (mass_2 L - val (y (-t)))) (Ioi 0) :=
    finite (((measurable_exp_eq_of_cont_lem_2 anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CoreArithmeticExtendNs4.convex_measure_le_lem_156 _)) <|
      integral_le_of_measurable_tendsto_lem (fun n => measurable_id'.mul (((measurable_exp_eq_of_cont_lem_2 (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_eq_lem_292 ht).const_sub _).const_mul t))
        (.of_forall fun n => (integral_le_lem_128 (u n)).trans (ENNReal.ofReal_le_ofReal (IsMvpolyPolyCardExistsPred10 n)))
  refine ⟨anti, left, CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (sub_nonpos.1 (le_of_eq ?_)), CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (le_of_eq ?_), pos, ?_⟩
  · exact convex_measure_eq_zero_of_integrable_lem neg (sub_nonneg.2 (CoreArithmeticExtendNs4.convex_measure_le_lem_156 _))
      fun t => sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup y _)) _
  · exact convex_measure_eq_zero_of_integrable_lem pos (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) fun t => ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem integral_le_lem_30 (x y : FilteredRingGrading L) : ∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2 ≤ 2 * integralDef_40 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.schemes_curves_eq_lem_2 := by
  have i₁ := (integrable_eq_lem_78 x y).integrable_sq.const_mul 2
  have i₂ := (convex_measure_eq_lem_464 x y).integrable_sq.const_mul 2
  rw [← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), integral_eq_lem_296, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (convex_measure_eq_lem_2558 x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_le_lem_104 (x y v : FilteredRingGrading L) (r : ℝ) :
    coeffAbsSumDef x y r + coeffAbsSumDef y x r ≤ coeffAbsSumDef x v r + coeffAbsSumDef v x r + ∫ a, convexMeasureDef_34 (v.step a) (y.step a) := by
  have h₁ := integral_le_lem_18 x v y r 0
  have h₂ := integral_le_lem_18 y v x 0 r
  have h₃ := integral_add (integrable_integral_eq_lem_6 v y 0) (integrable_integral_eq_lem_6 y v 0)
  simp only [add_zero, zero_add, sub_zero, ← convex_measure_le_lem_906, coeffAbsSumDef] at *
  linarith

theorem integral_eq_lem_476 (x y : FilteredRingGrading L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (coeffAbsSumDef x y r + coeffAbsSumDef y x r) = ENNReal.ofReal (integralDef_40 x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => coeffAbsSumDef x y r + coeffAbsSumDef y x r) (Ioi 0) := (integrable_eq_lem_38 x y).add (integrable_eq_lem_38 y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _)),
    integral_eq_lem_186, integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem convex_measure_le_of_tendsto_integral_lem {x y : FilteredRingGrading L} {v : ℕ → FilteredRingGrading L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, convexMeasureDef_34 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (IsMvpolyPolyCardExistsPred10 : ∀ᶠ n in atTop, integralDef_40 x (v n) ≤ C) : integralDef_40 x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => coeffAbsSumDef x (v n) r + coeffAbsSumDef (v n) x r) atTop (𝓝 (coeffAbsSumDef x y r + coeffAbsSumDef y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := integral_le_lem_104 x y (v n) r
    have h₂ := integral_le_lem_104 x (v n) y r
    simp only [convex_measure_le_lem_2826 (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have integral_le_of_cont_measurable_lem := integral_le_of_measurable_tendsto_lem (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (integral_eq_lem_276 x (v n)).measurable.fun_add (integral_eq_lem_276 (v n) x).measurable) (.of_forall conv)
    (IsMvpolyPolyCardExistsPred10.mono fun n hn => by
      rw [integral_eq_lem_476]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact sqrt_eq_zero_lem_4 _ _))
  rw [integral_eq_lem_476, ENNReal.ofReal_le_ofReal_iff (by positivity)] at integral_le_of_cont_measurable_lem
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_eq_lem_616 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => convexMeasureDef_34 p (s n)) atTop (𝓝 (convexMeasureDef_34 p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := convex_measure_eq_zero_lem_780 p (s n) b
  have h₂ := convex_measure_eq_zero_lem_780 p b (s n)
  rw [convex_measure_le_lem_2826 b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem tendsto_exists_lem_44 (u : ℕ → FilteredRingGrading L) (h : ∀ N n m, N ≤ n → N ≤ m → integralDef_40 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => integralDef_40 (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => integralDef_40 (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := tendsto_mem_lem_2 ((convex_measure_eq_lem_5616 sum).mono fun a => tendsto_exists_lem_6)
  have IsMvpolyPolyCardExistsPred10 : ∀ n, ∫ s, s ^ 2 ∂(u n).schemes_curves_eq_lem_2 ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).schemes_curves_eq_lem_2 := fun n => by
    refine (integral_le_lem_30 (u n) (u 0)).trans ?_
    gcongr
    exacts [sqrt_eq_zero_lem_4 _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : FilteredRingGrading L := .convexMeasureDef_16 s (convex_measure_prop_of_tendsto_integral_lem anti left lim IsMvpolyPolyCardExistsPred10)
  have sum_ne_zero_of_abs_lem : ∀ n, ∀ᶠ m in atTop, integralDef_40 (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have polynomial_rings_eq_lem_2166 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, convexMeasureDef_34 ((u n).step a) (y.step a) ≤ √(mass_2 L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_142 _ y) (.of_forall fun a => convex_measure_le_lem_3026 _ _)]
    refine integral_le_of_measurable_tendsto_lem (fun m => measurable_abs_integral_eq_lem (u n) (u m)) (lim.mono fun a => tendsto_eq_lem_616 _)
      ((sum_ne_zero_of_abs_lem n).mono fun m hm => (integral_le_lem_80 _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, convexMeasureDef_34 ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => convex_measure_le_lem_3026 _ _) one (by simpa using polynomial_rings_eq_lem_2166.const_mul √(mass_2 L))
  exact ⟨y, squeeze_zero (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => convex_measure_le_of_tendsto_integral_lem (by positivity) l1 (sum_ne_zero_of_abs_lem n)) polynomial_rings_eq_lem_2166⟩

end PlacedTensorLiouville.ConvexMeasureNs914
