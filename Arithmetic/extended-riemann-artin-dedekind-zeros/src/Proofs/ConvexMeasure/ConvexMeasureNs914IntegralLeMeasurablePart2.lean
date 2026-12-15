module

public import Proofs.ConvexMeasure.ConvexMeasureNs914SqrtEqZeroPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_le_of_measurable_tendsto_lem {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (IsMvpolyPolyCardExistsPred10 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' IsMvpolyPolyCardExistsPred10.frequently

theorem integral_le_lem_80 (x y : FilteredRingGrading L) :
    ∫⁻ a, ENNReal.ofReal (convexMeasureDef_34 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(mass_2 L) * integralDef_40 x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_142 x y)
    (ae_of_all _ fun _ => convex_measure_le_lem_3026 _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integrable_integral_le_lem_10 x y))

theorem convex_measure_eq_lem_5616 {x y : ℕ → FilteredRingGrading L} (h : Summable fun n => integralDef_40 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => convexMeasureDef_34 ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (convexMeasureDef_34 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_abs_integral_eq_lem _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_le_lem_80 _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (sqrt_eq_zero_lem_4 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurable_abs_integral_eq_lem (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (convex_measure_le_lem_3026 _ _)] using ENNReal.summable_toReal ha.ne

theorem tendsto_eq_lem_116 {x : ℕ → FilteredRingGrading L} {y : FilteredRingGrading L}
    (h : Tendsto (fun n => integralDef_40 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => integralDef_40 (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (convex_measure_eq_lem_5616 (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_exists_lem_6 {s : ℕ → L} (h : Summable fun n => convexMeasureDef_34 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := ConvexMeasureNs2062.convexMeasureDef_22
  have _ := ConvexMeasureNs2062.matrix_exists_of_lin_indep_lem (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem tendsto_mem_lem_2 {u : ℕ → FilteredRingGrading L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have h_step_hyp_226 : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    convex_measure_le_of_tendsto_lem_22 (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have PolynomialRingsNs1186 : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => h_step_hyp_226 a ha c hc.1 hc.2.le
  have MatrixLinearNs1124 : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => ConvexMeasureNs2062.convex_measure_le_lem_2072 (MatrixLinearNs1124 a ha a' h'))
    rw [← ConvexMeasureNs2062.convex_measure_le_lem_460 (PolynomialRingsNs1186 a ha) hle]
    exact hw a ha

theorem abs_integral_le_lem_2 (x : FilteredRingGrading L) : ∫⁻ t in Ioi (0:ℝ), x.schemes_curves_eq_lem_2 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.schemes_curves_eq_lem_2) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (measurable_prod_mem_lem x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem integral_le_lem_28 (x : FilteredRingGrading L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (abs_integral_le_lem_2 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← convex_measure_eq_lem_1800, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem integral_le_lem_128 (x : FilteredRingGrading L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (mass_2 L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (abs_integral_le_lem_2 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← integrable_integral_lt_lem_4, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_eq_lem_292 {s : ℕ → L} {b : L} (h : Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact abs_le_lem_772 _ _) h

theorem convex_measure_eq_zero_of_integrable_lem {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact coeff_ne_zero_of_val_lem (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integrable_prop_of_measurable_tendsto_lem {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (matrixLinearDef_936 : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (IsMvpolyPolyCardExistsPred10 : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ matrixLinearDef_936))).2 ((integral_le_of_measurable_tendsto_lem hf lim (.of_forall IsMvpolyPolyCardExistsPred10)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem convex_measure_prop_of_tendsto_integral_lem {u : ℕ → FilteredRingGrading L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => convexMeasureDef_34 ((u n).step a) (y a)) atTop (𝓝 0))
    (IsMvpolyPolyCardExistsPred10 : ∀ n, ∫ s, s ^ 2 ∂(u n).schemes_curves_eq_lem_2 ≤ B) :
    ConvexMeasureRingNs y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integrable_prop_of_measurable_tendsto_lem (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (FilteredRingGrading.convex_measure_le_lem_4022 _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_eq_lem_292 ht).const_mul t))
      fun n => (integral_le_lem_28 (u n)).trans (ENNReal.ofReal_le_ofReal (IsMvpolyPolyCardExistsPred10 n))
  have h_step_hyp_39940 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (mass_2 L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have h_step_hyp_29782 : IntegrableOn (fun t => t * (mass_2 L - val (y (-t)))) (Ioi 0) :=
    integrable_prop_of_measurable_tendsto_lem (f := fun n t => t * (mass_2 L - val ((u n).step (-t))))
      (fun n => h_step_hyp_39940 _ (u n).anti) (h_step_hyp_39940 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_156 _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendsto_eq_lem_292 ht).const_sub _).const_mul t))
      fun n => (integral_le_lem_128 (u n)).trans (ENNReal.ofReal_le_ofReal (IsMvpolyPolyCardExistsPred10 n))
  have bot : ⨅ a, y a = ⊥ := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (le_of_eq
    (convex_measure_eq_zero_of_integrable_lem (g := fun t => val (y t)) hPos (FilteredRingGrading.convex_measure_le_lem_4022 _)
      fun t => ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (by
    linarith [convex_measure_eq_zero_of_integrable_lem (g := fun t => mass_2 L - val (y (-t))) h_step_hyp_29782
      (sub_nonneg.2 (FilteredRingGrading.convex_measure_le_lem_156 (⨆ a, y a)))
      fun t => sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using h_step_hyp_29782.neg

theorem integral_le_lem_30 (x y : FilteredRingGrading L) :
    ∫ s, s ^ 2 ∂x.schemes_curves_eq_lem_2 ≤ 2 * integralDef_40 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.schemes_curves_eq_lem_2 := by
  have h1 := ((integrable_eq_lem_78 x y).integrable_sq).const_mul 2
  have h2 := ((convex_measure_eq_lem_464 x y).integrable_sq).const_mul 2
  rw [← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), integral_eq_lem_296, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (convex_measure_eq_lem_2558 x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_le_lem_104 (x y v : FilteredRingGrading L) (r : ℝ) :
    coeffAbsSumDef x y r + coeffAbsSumDef y x r ≤ coeffAbsSumDef x v r + coeffAbsSumDef v x r + ∫ a, convexMeasureDef_34 (v.step a) (y.step a) := by
  have h1 := integral_le_lem_18 x v y r 0
  have h2 := integral_le_lem_18 y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : coeffAbsSumDef v y 0 + coeffAbsSumDef y v 0 = ∫ a, convexMeasureDef_34 (v.step a) (y.step a) := by
    simpa [FilteredRingGrading.coeffAbsSumDef, convex_measure_le_lem_906] using (integral_add (integrable_integral_eq_lem_6 v y 0) (integrable_integral_eq_lem_6 y v 0)).symm
  linarith

theorem integral_eq_lem_476 (x y : FilteredRingGrading L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (coeffAbsSumDef x y r + coeffAbsSumDef y x r) =
      ENNReal.ofReal (integralDef_40 x y ^ 2 / 2) := by
  rw [integral_eq_lem_186, ← integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => coeffAbsSumDef x y r + coeffAbsSumDef y x r)
      ((integrable_eq_lem_38 x y).add (integrable_eq_lem_38 y x))
      (ae_of_all _ fun r => add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _))]

theorem convex_measure_le_of_tendsto_integral_lem {x y : FilteredRingGrading L} {v : ℕ → FilteredRingGrading L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, convexMeasureDef_34 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (IsMvpolyPolyCardExistsPred10 : ∀ᶠ n in atTop, integralDef_40 x (v n) ≤ C) : integralDef_40 x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, convexMeasureDef_34 ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => convex_measure_le_lem_3026 _ _
  have hm : ∀ a b : FilteredRingGrading L, Measurable (coeffAbsSumDef a b) := fun a b => (integral_eq_lem_276 a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (coeffAbsSumDef x y r + coeffAbsSumDef y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine integral_le_of_measurable_tendsto_lem
      (f := fun n r => min (coeffAbsSumDef x y r + coeffAbsSumDef y x r) (coeffAbsSumDef x (v n) r + coeffAbsSumDef (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (IsMvpolyPolyCardExistsPred10.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (coeffAbsSumDef x y r + coeffAbsSumDef y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [integral_le_lem_104 x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [integral_eq_lem_476]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sqrt_eq_zero_lem_4 x (v n)])
  rw [integral_eq_lem_476, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [sqrt_eq_zero_lem_4 x y]

theorem tendsto_eq_lem_616 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => convexMeasureDef_34 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => convexMeasureDef_34 p (s n)) atTop (𝓝 (convexMeasureDef_34 p b)) := by
  let _ : MetricSpace L := ConvexMeasureNs2062.convexMeasureDef_22
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem tendsto_exists_lem_44 (u : ℕ → FilteredRingGrading L)
    (h : ∀ N n m, N ≤ n → N ≤ m → integralDef_40 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => integralDef_40 (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := tendsto_mem_lem_2 (u := u)
    ((convex_measure_eq_lem_5616 (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      tendsto_exists_lem_6 (s := fun n => (u n).step a) ha)
  have hy : ConvexMeasureRingNs y := convex_measure_prop_of_tendsto_integral_lem (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).schemes_curves_eq_lem_2) anti left lim
    fun n => by
      nlinarith [integral_le_lem_30 (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, sqrt_eq_zero_lem_4 (u n) (u 0)]
  have polynomial_rings_eq_lem_2166 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, convexMeasureDef_34 ((u m).step a) ((FilteredRingGrading.convexMeasureDef_16 y hy).step a) ≤ √(mass_2 L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_eq_lem_142 (u m) (FilteredRingGrading.convexMeasureDef_16 y hy)) (ae_of_all _ fun a => convex_measure_le_lem_3026 _ _)]
    exact integral_le_of_measurable_tendsto_lem (fun j => measurable_abs_integral_eq_lem (u m) (u j))
      (lim.mono fun a ha => tendsto_eq_lem_616 _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (integral_le_lem_80 _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have h_ne_zero_hyp_608 : Tendsto (fun m => ∫ a, convexMeasureDef_34 ((u m).step a) ((FilteredRingGrading.convexMeasureDef_16 y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => convex_measure_le_lem_3026 _ _) hl
      (by simpa using polynomial_rings_eq_lem_2166.const_mul (√(mass_2 L)))
  exact ⟨FilteredRingGrading.convexMeasureDef_16 y hy, squeeze_zero (fun n => sqrt_eq_zero_lem_4 _ _) (fun n => convex_measure_le_of_tendsto_integral_lem
    (v := u) (by positivity) h_ne_zero_hyp_608 ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    polynomial_rings_eq_lem_2166⟩

end PlacedTensorLiouville.ConvexMeasureNs914
