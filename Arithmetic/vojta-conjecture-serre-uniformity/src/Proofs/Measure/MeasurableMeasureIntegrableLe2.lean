module

public import Proofs.Measure.MeasurableMeasureIntegrableLe18

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem integral_ennreal_le_of_measurable_lem {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (aux_sym_2926 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' aux_sym_2926.frequently

theorem integral_ennreal_le_lem_5 (x y : aux_sym_6440 L) :
    ∫⁻ a, ENNReal.ofReal (aux_decl_247 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(aux_sym_127 L) * integralDef_9 x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_lem_56 x y) (.of_forall fun a => aux_le_lem_7355 _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_le_lem_29 x y)

theorem aux_lem_24721 {x y : ℕ → aux_sym_6440 L} (h : Summable fun n => integralDef_9 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => aux_decl_247 ((x n).step a) ((y n).step a) := by
  have aux_sym_8596 : ∀ n, Measurable fun a => ENNReal.ofReal (aux_decl_247 ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_lem_6 _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (aux_decl_247 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (aux_sym_8596 n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_ennreal_le_lem_5 (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (aux_sym_7295 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum aux_sym_8596) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (aux_le_lem_7355 _ _)] using ENNReal.summable_toReal ha.ne

theorem tendsto_nhds_exists_lem_2 {x : ℕ → aux_sym_6440 L} {y : aux_sym_6440 L} (h : Tendsto (fun n => integralDef_9 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => integralDef_9 (x (k n)) y :=
    .of_nonneg_of_le (fun n => aux_sym_7295 _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (aux_lem_24721 (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_nhds_exists_lem {s : ℕ → L} (h : Summable fun n => aux_decl_247 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0) := by
  let := AuxStruct315.distDef_2 (L := L)
  have aux_sym_3169 : CauchySeq s := cauchySeq_of_summable_dist h
  exact aux_lem_21994 s (Metric.cauchySeq_iff.1 aux_sym_3169)

theorem tendsto_nhds_eq_lem {u : ℕ → aux_sym_6440 L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => aux_decl_247 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => aux_decl_247 ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le_of_tendsto_eventually_lem_5 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have h_step_16941 : Antitone fun a => val (y a) := fun a b h => AuxStruct315.aux_sym_5520 (anti h)
    filter_upwards [h, h_step_16941.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using AuxStruct315.aux_sym_5520 (below a ha b hb)
    exact aux_eq_lem_1841 (above a ha) le ▸ hs a ha

theorem integral_ennreal_le_lem_3 (x : aux_sym_6440 L) : ∫⁻ t in Ioi (0:ℝ), x.aux_decl_3 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.aux_decl_3 (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (aux_lem_10232 x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem integral_ennreal_le_lem_2 (x : aux_sym_6440 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (integral_ennreal_le_lem_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← aux_eq_lem_3850, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem integral_ennreal_le_lem_8 (x : aux_sym_6440 L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (aux_sym_127 L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (integral_ennreal_le_lem_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← aux_eq_lem_10225, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_nhds_lem_153 {s : ℕ → L} {b : L} (h : Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => aux_le_lem_3476 _ _) h)

theorem eq_zero_of_integrable_lem {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem of_integral_tendsto_lem {u : ℕ → aux_sym_6440 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((u n).step a) (y a)) atTop (𝓝 0)) (aux_sym_2926 : ∀ n, ∫ s, s ^ 2 ∂(u n).aux_decl_3 ≤ B) :
    AuxNs639 y := by
  have aux_sym_8596 : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => AuxStruct315.aux_sym_5520 (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun aux_sym_9945 g₀ le => ⟨(measurable_id'.mul aux_sym_9945).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (aux_sym_8596 anti) (fun _ => aux_sym_7861.aux_sym_10201 _) <| integral_ennreal_le_of_measurable_lem
      (fun n => measurable_id'.mul (aux_sym_8596 (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_nhds_lem_153 ht).const_mul t))
      (.of_forall fun n => (integral_ennreal_le_lem_2 (u n)).trans (ENNReal.ofReal_le_ofReal (aux_sym_2926 n)))
  have neg : IntegrableOn (fun t => t * (aux_sym_127 L - val (y (-t)))) (Ioi 0) :=
    finite (((aux_sym_8596 anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (aux_sym_7861.aux_sym_630 _)) <|
      integral_ennreal_le_of_measurable_lem (fun n => measurable_id'.mul (((aux_sym_8596 (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_nhds_lem_153 ht).const_sub _).const_mul t))
        (.of_forall fun n => (integral_ennreal_le_lem_8 (u n)).trans (ENNReal.ofReal_le_ofReal (aux_sym_2926 n)))
  refine ⟨anti, left, aux_sym_7861.aux_eq_lem_10454 (sub_nonpos.1 (le_of_eq ?_)), aux_sym_7861.aux_eq_lem_16269 (le_of_eq ?_), pos, ?_⟩
  · exact eq_zero_of_integrable_lem neg (sub_nonneg.2 (aux_sym_7861.aux_sym_630 _))
      fun t => sub_le_sub_left (AuxStruct315.aux_sym_5520 (le_iSup y _)) _
  · exact eq_zero_of_integrable_lem pos (aux_sym_7861.aux_sym_10201 _) fun t => AuxStruct315.aux_sym_5520 (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem integral_le_lem_7 (x y : aux_sym_6440 L) : ∫ s, s ^ 2 ∂x.aux_decl_3 ≤ 2 * integralDef_9 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.aux_decl_3 := by
  have i₁ := (aux_lem_12269 x y).integrable_sq.const_mul 2
  have i₂ := (aux_lem_1879 x y).integrable_sq.const_mul 2
  rw [← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), integral_eq_lem_76, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (aux_lem_11108 x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_le_lem_36 (x y v : aux_sym_6440 L) (r : ℝ) :
    aux_sym_3447 x y r + aux_sym_3447 y x r ≤ aux_sym_3447 x v r + aux_sym_3447 v x r + ∫ a, aux_decl_247 (v.step a) (y.step a) := by
  have h₁ := aux_le_lem_1217 x v y r 0
  have h₂ := aux_le_lem_1217 y v x 0 r
  have h₃ := integral_add (integrable_lem_19 v y 0) (integrable_lem_19 y v 0)
  simp only [add_zero, zero_add, sub_zero, ← aux_eq_lem_3486, aux_sym_3447] at *
  linarith

theorem integral_ennreal_lem_8 (x y : aux_sym_6440 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (aux_sym_3447 x y r + aux_sym_3447 y x r) = ENNReal.ofReal (integralDef_9 x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => aux_sym_3447 x y r + aux_sym_3447 y x r) (Ioi 0) := (integrable_lem_15 x y).add (integrable_lem_15 y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _)),
    integral_eq_lem_51, integral_add (integrable_lem_15 x y) (integrable_lem_15 y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem le_of_integral_tendsto_lem {x y : aux_sym_6440 L} {v : ℕ → aux_sym_6440 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, aux_decl_247 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (aux_sym_2926 : ∀ᶠ n in atTop, integralDef_9 x (v n) ≤ C) : integralDef_9 x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => aux_sym_3447 x (v n) r + aux_sym_3447 (v n) x r) atTop (𝓝 (aux_sym_3447 x y r + aux_sym_3447 y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := integral_le_lem_36 x y (v n) r
    have h₂ := integral_le_lem_36 x (v n) y r
    simp only [aux_eq_lem_10867 (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have aux_sym_4172 := integral_ennreal_le_of_measurable_lem (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (aux_lem_19822 x (v n)).measurable.fun_add (aux_lem_19822 (v n) x).measurable) (.of_forall conv)
    (aux_sym_2926.mono fun n hn => by
      rw [integral_ennreal_lem_8]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact aux_sym_7295 _ _))
  rw [integral_ennreal_lem_8, ENNReal.ofReal_le_ofReal_iff (by positivity)] at aux_sym_4172
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_nhds_lem_300 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => aux_decl_247 p (s n)) atTop (𝓝 (aux_decl_247 p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := aux_le_lem_7107 p (s n) b
  have h₂ := aux_le_lem_7107 p b (s n)
  rw [aux_eq_lem_10867 b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem tendsto_nhds_exists_lem_15 (u : ℕ → aux_sym_6440 L) (h : ∀ N n m, N ≤ n → N ≤ m → integralDef_9 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => integralDef_9 (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => integralDef_9 (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => aux_sym_7295 _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := tendsto_nhds_eq_lem ((aux_lem_24721 sum).mono fun a => tendsto_nhds_exists_lem)
  have aux_sym_2926 : ∀ n, ∫ s, s ^ 2 ∂(u n).aux_decl_3 ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).aux_decl_3 := fun n => by
    refine (integral_le_lem_7 (u n) (u 0)).trans ?_
    gcongr
    exacts [aux_sym_7295 _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : aux_sym_6440 L := .aux_decl_157 s (of_integral_tendsto_lem anti left lim aux_sym_2926)
  have aux_sym_3679 : ∀ n, ∀ᶠ m in atTop, integralDef_9 (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have aux_sym_3431 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, aux_decl_247 ((u n).step a) (y.step a) ≤ √(aux_sym_127 L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_lem_56 _ y) (.of_forall fun a => aux_le_lem_7355 _ _)]
    refine integral_ennreal_le_of_measurable_lem (fun m => measurable_lem_6 (u n) (u m)) (lim.mono fun a => tendsto_nhds_lem_300 _)
      ((aux_sym_3679 n).mono fun m hm => (integral_ennreal_le_lem_5 _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, aux_decl_247 ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => aux_le_lem_7355 _ _) one (by simpa using aux_sym_3431.const_mul √(aux_sym_127 L))
  exact ⟨y, squeeze_zero (fun n => aux_sym_7295 _ _) (fun n => le_of_integral_tendsto_lem (by positivity) l1 (aux_sym_3679 n)) aux_sym_3431⟩

end aux_sym_4249.AuxNs2919
