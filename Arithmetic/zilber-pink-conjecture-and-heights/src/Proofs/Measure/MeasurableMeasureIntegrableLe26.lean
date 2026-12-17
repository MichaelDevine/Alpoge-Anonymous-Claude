module

public import Proofs.Measure.MeasurableMeasureIntegrableLe70

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem integral_ennreal_le_of_measurable_lem {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (aux_sym_2926 : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' aux_sym_2926.frequently

theorem integral_ennreal_le_lem_5 (x y : aux_sym_6440 L) :
    ∫⁻ a, ENNReal.ofReal (aux_decl_247 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(aux_sym_127 L) * integralDef_9 x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_lem_56 x y)
    (ae_of_all _ fun _ => aux_le_lem_7355 _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integral_le_lem_29 x y))

theorem aux_lem_24721 {x y : ℕ → aux_sym_6440 L} (h : Summable fun n => integralDef_9 (x n) (y n)) :
    ∀ᵐ a, Summable fun n => aux_decl_247 ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (aux_decl_247 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_lem_6 _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_ennreal_le_lem_5 _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (aux_sym_7295 _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurable_lem_6 (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (aux_le_lem_7355 _ _)] using ENNReal.summable_toReal ha.ne

theorem tendsto_nhds_exists_lem_2 {x : ℕ → aux_sym_6440 L} {y : aux_sym_6440 L}
    (h : Tendsto (fun n => integralDef_9 (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => integralDef_9 (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (aux_lem_24721 (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => aux_sym_7295 _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendsto_nhds_exists_lem {s : ℕ → L} (h : Summable fun n => aux_decl_247 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := AuxStruct315.distDef_2
  have _ := AuxStruct315.aux_lem_277 (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem tendsto_nhds_eq_lem {u : ℕ → aux_sym_6440 L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => aux_decl_247 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => aux_decl_247 ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => aux_decl_247 ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have h_step_178 : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    le_of_tendsto_eventually_lem_5 (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have aux_sym_5369 : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => h_step_178 a ha c hc.1 hc.2.le
  have aux_sym_4354 : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => AuxStruct315.aux_sym_5520 (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => AuxStruct315.aux_sym_5520 (aux_sym_4354 a ha a' h'))
    rw [← AuxStruct315.aux_eq_lem_1841 (aux_sym_5369 a ha) hle]
    exact hw a ha

theorem integral_ennreal_le_lem_3 (x : aux_sym_6440 L) : ∫⁻ t in Ioi (0:ℝ), x.aux_decl_3 {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.aux_decl_3) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (aux_lem_10232 x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem integral_ennreal_le_lem_2 (x : aux_sym_6440 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (integral_ennreal_le_lem_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← aux_eq_lem_3850, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem integral_ennreal_le_lem_8 (x : aux_sym_6440 L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (aux_sym_127 L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.aux_decl_3) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (integral_ennreal_le_lem_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← aux_eq_lem_10225, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_nhds_lem_153 {s : ℕ → L} {b : L} (h : Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact aux_le_lem_3476 _ _) h

theorem eq_zero_of_integrable_lem {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra aux_sym_8036
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact aux_sym_8036 (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integrable_of_measurable_measure_lem_3 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (aux_sym_6713 : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (aux_sym_2926 : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ aux_sym_6713))).2 ((integral_ennreal_le_of_measurable_lem hf lim (.of_forall aux_sym_2926)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem of_integral_tendsto_lem {u : ℕ → aux_sym_6440 L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => aux_decl_247 ((u n).step a) (y a)) atTop (𝓝 0))
    (aux_sym_2926 : ∀ n, ∫ s, s ^ 2 ∂(u n).aux_decl_3 ≤ B) :
    AuxNs639 y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => AuxStruct315.aux_sym_5520 (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integrable_of_measurable_measure_lem_3 (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (aux_sym_6440.aux_sym_10201 _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_nhds_lem_153 ht).const_mul t))
      fun n => (integral_ennreal_le_lem_2 (u n)).trans (ENNReal.ofReal_le_ofReal (aux_sym_2926 n))
  have h_step_35251 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (aux_sym_127 L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have h_step_26314 : IntegrableOn (fun t => t * (aux_sym_127 L - val (y (-t)))) (Ioi 0) :=
    integrable_of_measurable_measure_lem_3 (f := fun n t => t * (aux_sym_127 L - val ((u n).step (-t))))
      (fun n => h_step_35251 _ (u n).anti) (h_step_35251 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (aux_sym_6440.aux_sym_630 _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendsto_nhds_lem_153 ht).const_sub _).const_mul t))
      fun n => (integral_ennreal_le_lem_8 (u n)).trans (ENNReal.ofReal_le_ofReal (aux_sym_2926 n))
  have bot : ⨅ a, y a = ⊥ := aux_sym_7861.aux_eq_lem_16269 (le_of_eq
    (eq_zero_of_integrable_lem (g := fun t => val (y t)) hPos (aux_sym_6440.aux_sym_10201 _)
      fun t => AuxStruct315.aux_sym_5520 (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := aux_sym_7861.aux_eq_lem_10454 (by
    linarith [eq_zero_of_integrable_lem (g := fun t => aux_sym_127 L - val (y (-t))) h_step_26314
      (sub_nonneg.2 (aux_sym_6440.aux_sym_630 (⨆ a, y a)))
      fun t => sub_le_sub_left (AuxStruct315.aux_sym_5520 (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using h_step_26314.neg

theorem integral_le_lem_7 (x y : aux_sym_6440 L) :
    ∫ s, s ^ 2 ∂x.aux_decl_3 ≤ 2 * integralDef_9 x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.aux_decl_3 := by
  have h1 := ((aux_lem_12269 x y).integrable_sq).const_mul 2
  have h2 := ((aux_lem_1879 x y).integrable_sq).const_mul 2
  rw [← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), integral_eq_lem_76, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (aux_lem_11108 x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem integral_le_lem_36 (x y v : aux_sym_6440 L) (r : ℝ) :
    aux_sym_3447 x y r + aux_sym_3447 y x r ≤ aux_sym_3447 x v r + aux_sym_3447 v x r + ∫ a, aux_decl_247 (v.step a) (y.step a) := by
  have h1 := aux_le_lem_1217 x v y r 0
  have h2 := aux_le_lem_1217 y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : aux_sym_3447 v y 0 + aux_sym_3447 y v 0 = ∫ a, aux_decl_247 (v.step a) (y.step a) := by
    simpa [aux_sym_6440.aux_sym_3447, aux_eq_lem_3486] using (integral_add (integrable_lem_19 v y 0) (integrable_lem_19 y v 0)).symm
  linarith

theorem integral_ennreal_lem_8 (x y : aux_sym_6440 L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (aux_sym_3447 x y r + aux_sym_3447 y x r) =
      ENNReal.ofReal (integralDef_9 x y ^ 2 / 2) := by
  rw [integral_eq_lem_51, ← integral_add (integrable_lem_15 x y) (integrable_lem_15 y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => aux_sym_3447 x y r + aux_sym_3447 y x r)
      ((integrable_lem_15 x y).add (integrable_lem_15 y x))
      (ae_of_all _ fun r => add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _))]

theorem le_of_integral_tendsto_lem {x y : aux_sym_6440 L} {v : ℕ → aux_sym_6440 L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, aux_decl_247 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (aux_sym_2926 : ∀ᶠ n in atTop, integralDef_9 x (v n) ≤ C) : integralDef_9 x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, aux_decl_247 ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => aux_le_lem_7355 _ _
  have hm : ∀ a b : aux_sym_6440 L, Measurable (aux_sym_3447 a b) := fun a b => (aux_lem_19822 a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (aux_sym_3447 x y r + aux_sym_3447 y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine integral_ennreal_le_of_measurable_lem
      (f := fun n r => min (aux_sym_3447 x y r + aux_sym_3447 y x r) (aux_sym_3447 x (v n) r + aux_sym_3447 (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (aux_sym_2926.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (aux_sym_3447 x y r + aux_sym_3447 y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [integral_le_lem_36 x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [integral_ennreal_lem_8]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [aux_sym_7295 x (v n)])
  rw [integral_ennreal_lem_8, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [aux_sym_7295 x y]

theorem tendsto_nhds_lem_300 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => aux_decl_247 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => aux_decl_247 p (s n)) atTop (𝓝 (aux_decl_247 p b)) := by
  let _ : MetricSpace L := AuxStruct315.distDef_2
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem tendsto_nhds_exists_lem_15 (u : ℕ → aux_sym_6440 L)
    (h : ∀ N n m, N ≤ n → N ≤ m → integralDef_9 (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => integralDef_9 (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := tendsto_nhds_eq_lem (u := u)
    ((aux_lem_24721 (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => aux_sym_7295 _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      tendsto_nhds_exists_lem (s := fun n => (u n).step a) ha)
  have hy : AuxNs639 y := of_integral_tendsto_lem (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).aux_decl_3) anti left lim
    fun n => by
      nlinarith [integral_le_lem_7 (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, aux_sym_7295 (u n) (u 0)]
  have aux_sym_3431 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, aux_decl_247 ((u m).step a) ((aux_sym_6440.aux_decl_157 y hy).step a) ≤ √(aux_sym_127 L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_lem_56 (u m) (aux_sym_6440.aux_decl_157 y hy)) (ae_of_all _ fun a => aux_le_lem_7355 _ _)]
    exact integral_ennreal_le_of_measurable_lem (fun j => measurable_lem_6 (u m) (u j))
      (lim.mono fun a ha => tendsto_nhds_lem_300 _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (integral_ennreal_le_lem_5 _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have h_step_17229 : Tendsto (fun m => ∫ a, aux_decl_247 ((u m).step a) ((aux_sym_6440.aux_decl_157 y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => aux_le_lem_7355 _ _) hl
      (by simpa using aux_sym_3431.const_mul (√(aux_sym_127 L)))
  exact ⟨aux_sym_6440.aux_decl_157 y hy, squeeze_zero (fun n => aux_sym_7295 _ _) (fun n => le_of_integral_tendsto_lem
    (v := u) (by positivity) h_step_17229 ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    aux_sym_3431⟩

end aux_sym_4249.AuxNs2919
