module
public import Proofs.ConvexMeasure.WittSubspaceNs8Depth
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasureEq

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open MeasureTheory Set
open scoped ENNReal

private theorem exp_le_lem_108 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    depth m c μ ≤ m / 8 * min μ 1 * Real.exp (-c) := by
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ} ⊆
      Ioo 0 (m / 8 * min μ 1 * Real.exp (-c)) := by
    rintro v ⟨core_arithmetic_eq_lem_15176, hlt⟩
    refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
    have h1 := hlt.trans_le (log_le_lem_1160 hm core_arithmetic_eq_lem_15176 hμ)
    rw [ENNReal.ofReal_lt_ofReal_iff'] at h1
    have hpos : 0 < m * min μ 1 / (8 * v) := by positivity
    have h2 := (Real.lt_log_iff_exp_lt hpos).1 h1.1
    rw [lt_div_iff₀ (by positivity)] at h2
    have he := Real.exp_pos c
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ he]
    nlinarith
  unfold depth
  have hfin : volume (Ioo 0 (m / 8 * min μ 1 * Real.exp (-c))) ≠ ⊤ := by simp [Real.volume_Ioo]
  calc (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ}).toReal
      ≤ (volume (Ioo 0 (m / 8 * min μ 1 * Real.exp (-c)))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = m / 8 * min μ 1 * Real.exp (-c) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]

theorem integrable_eq_lem_250 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    IntegrableOn (fun c : ℝ => depth m c μ) (Ioi 0) := by
  have hg : IntegrableOn (fun c : ℝ => m / 8 * min μ 1 * Real.exp (-c)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hg.mono' ((convex_measure_le_lem_3638 hm μ).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold depth; exact ENNReal.toReal_nonneg)]
  exact exp_le_lem_108 hm hμ

private theorem integral_eq_lem_244 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = (∫⁻ v in Ioi 0, combinatorics_graph_prop_lem_824 m v μ).toReal := by
  have hfin : ∀ v : ℝ, 0 < v → combinatorics_graph_prop_lem_824 m v μ ≠ ⊤ := fun v core_arithmetic_eq_lem_15176 =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (log_le_lem_1160 hm core_arithmetic_eq_lem_15176 hμ)
  have hmeas : Measurable fun v : ℝ => combinatorics_graph_prop_lem_824 m v μ :=
    Antitone.measurable fun v v' h => convex_measure_le_lem_180 hm h μ
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun c => depth m c μ)
    (ae_of_all _ fun c => ENNReal.toReal_nonneg)
    (convex_measure_eq_of_measurable_lem_54 hm μ).aestronglyMeasurable]
  congr 1
  have h_integral_hyp_42 : ∫⁻ v in Ioi 0, ENNReal.ofReal (combinatorics_graph_prop_lem_824 m v μ).toReal =
      ∫⁻ t in Ioi 0, volume.restrict (Ioi (0 : ℝ)) {v | t < (combinatorics_graph_prop_lem_824 m v μ).toReal} :=
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v => ENNReal.toReal_nonneg)
      hmeas.ennreal_toReal.aemeasurable
  have h1 : ∫⁻ v in Ioi 0, combinatorics_graph_prop_lem_824 m v μ = ∫⁻ v in Ioi 0, ENNReal.ofReal (combinatorics_graph_prop_lem_824 m v μ).toReal :=
    setLIntegral_congr_fun measurableSet_Ioi (fun v core_arithmetic_eq_lem_15176 => (ENNReal.ofReal_toReal (hfin v core_arithmetic_eq_lem_15176)).symm)
  rw [h1, h_integral_hyp_42]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun c hc => ?_)
  have hc : (0 : ℝ) < c := hc
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have h_closed_hyp_32 : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ} =
      {v : ℝ | c < (combinatorics_graph_prop_lem_824 m v μ).toReal} ∩ Ioi 0 := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨core_arithmetic_eq_lem_15176, h⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v core_arithmetic_eq_lem_15176)).1 h, core_arithmetic_eq_lem_15176⟩
    · rintro ⟨h, core_arithmetic_eq_lem_15176⟩
      exact ⟨core_arithmetic_eq_lem_15176, (ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v core_arithmetic_eq_lem_15176)).2 h⟩
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ} ⊆ Ioo 0 (m * min μ 1 / 8) := by
    rintro v ⟨core_arithmetic_eq_lem_15176, h⟩
    refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
    by_contra hle
    push Not at hle
    rw [convex_measure_eq_zero_lem_838 hm hμ (by linarith : m * min μ 1 ≤ 8 * v)] at h
    simp at h
  have coeff_ne_zero_of_val_lem : volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < combinatorics_graph_prop_lem_824 m v μ} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hsub)
  rw [depth, ENNReal.ofReal_toReal coeff_ne_zero_of_val_lem, h_closed_hyp_32]

private theorem convex_measure_eq_of_measurable_lem_28 (m : ℝ) :
    Measurable fun p : ℝ × ℝ => contSumZmodDef m p.1 p.2 := by
  unfold contSumZmodDef
  fun_prop

private theorem integral_eq_lem_172 {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    ∫⁻ v in Ioi 0, contSumZmodDef m v u = ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) := by
  set k := 4 / (m * u) with h_step_hyp_58644
  have hk : 0 < k := by positivity
  have h_eq_hyp_9734 : ∀ v : ℝ, 4 * v / (m * u) = k * v := fun v => by rw [h_step_hyp_58644]; ring
  unfold contSumZmodDef
  simp_rw [h_eq_hyp_9734]
  set a := 1 - 2 * u with h_step_hyp_7092
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun v core_arithmetic_eq_lem_15176 => by
      have hv' : (0 : ℝ) < v := core_arithmetic_eq_lem_15176
      have : a - k * v ≤ 0 := by nlinarith
      simp [max_eq_right this])]
    simp
  · set T := a / k with h_step_hyp_58650
    have hT : 0 < T := div_pos ha hk
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h2 : ∫⁻ v in Ioi T, ENNReal.ofReal ((max (a - k * v) 0) ^ 2 / u) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun v core_arithmetic_eq_lem_15176 => by
        have hv' : T < v := core_arithmetic_eq_lem_15176
        have : a < k * v := by
          have := (div_lt_iff₀ hk).1 hv'
          linarith
        simp [sub_nonpos.2 this.le])]
      simp
    rw [h2, add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun v => ENNReal.ofReal ((a - k * v) ^ 2 / u))
      (fun v core_arithmetic_eq_lem_15176 => by
        have hv' : v ≤ T := core_arithmetic_eq_lem_15176.2
        have : k * v ≤ a := by
          have := (le_div_iff₀ hk).1 hv'
          linarith
        simp only [max_eq_left (sub_nonneg.2 this)])]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop)))
      (by
        filter_upwards with v
        positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => (a - k * v) ^ 3 * (-1 / (3 * k * u)))
        (fun x _ => by
          have h1 : HasDerivAt (fun v => a - k * v) (-k) x := by
            simpa using ((hasDerivAt_id' x).const_mul k).const_sub a
          have h := (h1.pow 3).mul_const (-1 / (3 * k * u))
          convert h using 1
          field_simp
          ring)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [max_eq_left ha.le, h_step_hyp_58650, h_step_hyp_58644]
    field_simp
    ring

private theorem integral_eq_lem_260 {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ∫⁻ u in Ioc 0 s, ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) =
      ENNReal.ofReal (m / 96 * (1 - (1 - 2 * s) ^ 4)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun u => ENNReal.ofReal (m * (1 - 2 * u) ^ 3 / 12))
    (fun u hu => by
      have hu' : u ≤ s := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      simp only [max_eq_left this])]
  rw [← ofReal_integral_eq_lintegral_ofReal ((Continuous.integrableOn_Ioc (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ≤ s := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => (1 - 2 * u) ^ 4 * (-m / 96))
      (fun x _ => by
        have h1 : HasDerivAt (fun u => 1 - 2 * u) (-2) x := by
          simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
        have h := (h1.pow 4).mul_const (-m / 96)
        convert h using 1
        push_cast
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private theorem integral_eq_lem_156 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫⁻ v in Ioi 0, combinatorics_graph_prop_lem_824 m v μ = ENNReal.ofReal (m / 96 * (1 - (max (1 - μ) 0) ^ 4)) := by
  unfold combinatorics_graph_prop_lem_824
  rw [lintegral_lintegral_swap (convex_measure_eq_of_measurable_lem_28 m).aemeasurable]
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun u hu => integral_eq_lem_172 hm hu.1)]
  rcases le_or_gt μ 1 with h1 | h1
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc, integral_eq_lem_260 hm (by positivity) (by linarith)]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - μ)]
    congr 2
    ring
  · rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 : ℝ) / 2 < μ / 2),
      lintegral_union measurableSet_Ioo
        (disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2))]
    have h2 : ∫⁻ u in Ioo (1 / 2) (μ / 2), ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun u hu => by
        have hu' : (1 : ℝ) / 2 < u := hu.1
        have : 1 - 2 * u ≤ 0 := by linarith
        simp [max_eq_right this])]
      simp
    rw [h2, add_zero, integral_eq_lem_260 hm (by norm_num) le_rfl,
      max_eq_right (by linarith : 1 - μ ≤ 0)]
    norm_num

theorem integral_eq_lem_12 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = m / 96 * (1 - (max (1 - μ) 0) ^ 4) := by
  rw [integral_eq_lem_244 hm hμ, integral_eq_lem_156 hm hμ,
    ENNReal.toReal_ofReal]
  have h1 : max (1 - μ) 0 ^ 4 ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  exact mul_nonneg (by positivity) (by linarith)

theorem exp_le_lem_296 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hc : 0 ≤ c) :
    depth m c μ ≤ m / 8 * min μ 1 * Real.exp (-c) := by
  exact exp_le_lem_108 hm hμ

theorem integral_le_of_log_lem {m μ Ω : ℝ} (hm : 1 ≤ m) (hμ : 0 < μ) (h_step_hyp_61992 : Real.log m ≤ Ω) :
    ∫ c in Ioi Ω, depth m c μ ≤ min μ 1 := by
  have hm0 : 0 < m := by linarith
  have h_ne_zero_hyp_572 : 0 ≤ Ω := (Real.log_nonneg hm).trans h_step_hyp_61992
  have hint : IntegrableOn (fun c => depth m c μ) (Ioi Ω) :=
    (integrable_eq_lem_250 hm0 hμ).mono_set (Ioi_subset_Ioi h_ne_zero_hyp_572)
  have hg : IntegrableOn (fun c : ℝ => m / 8 * min μ 1 * Real.exp (-c)) (Ioi Ω) :=
    (integrableOn_exp_neg_Ioi Ω).const_mul _
  have artin_galois_exists_of_submodule_matrix_lem : 0 ≤ min μ 1 := by positivity
  have matrix_linear_eq_lem_5150 : Real.exp (-Ω) ≤ 1 / m := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hm0 ?_
    rw [← Real.exp_log hm0]
    exact Real.exp_le_exp.2 h_step_hyp_61992
  calc ∫ c in Ioi Ω, depth m c μ ≤ ∫ c in Ioi Ω, m / 8 * min μ 1 * Real.exp (-c) :=
        setIntegral_mono_on hint hg measurableSet_Ioi
          (fun c hc => exp_le_lem_296 hm0 hμ (h_ne_zero_hyp_572.trans (le_of_lt hc)))
    _ = m / 8 * min μ 1 * Real.exp (-Ω) := by rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ m / 8 * min μ 1 * (1 / m) := by gcongr
    _ = min μ 1 / 8 := by field_simp
    _ ≤ min μ 1 := by linarith

private theorem convex_measure_eq_zero_lem_1108 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) (hu : 0 < u) (hu' : u ≤ 4 * μ / m) : contSumZmodDef m (j * μ) u = 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h_eq_hyp_9392 : m * u ≤ 4 * μ := by
    have := (le_div_iff₀ hm).1 hu'
    linarith
  have h1 : 1 ≤ 4 * (j * μ) / (m * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : max (1 - 2 * u - 4 * (j * μ) / (m * u)) 0 = 0 := max_eq_right (by linarith)
  rw [contSumZmodDef, h2]
  simp

private theorem sum_integral_mem_lem_4 (f : ℝ → ℝ≥0∞) {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ u in Ioc (4 * μ / m) ((2 * N + 2) * μ / m), f u =
      ∑ B ∈ Finset.Icc 2 N, ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), f u := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 4 * μ / m ≤ (2 * (N : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith
    have h2 : (2 * (N : ℝ) + 2) * μ / m ≤ (2 * ((N + 1 : ℕ) : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      push_cast
      nlinarith
    have h3 : 2 * ((N + 1 : ℕ) : ℝ) * μ / m = (2 * (N : ℝ) + 2) * μ / m := by
      push_cast
      ring
    rw [h3, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc h1 h2]

theorem sum_integral_mem_lem {B₁ : ℕ} {m μ : ℝ} (hm : m = 4 * ((B₁ : ℝ) + 1)) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) :
    combinatorics_graph_prop_lem_824 m (j * μ) μ = ∑ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have h_le_hyp_1738 : (2 * (B₁ : ℝ) + 2) * μ / m = μ / 2 := by
    rw [hm]
    field_simp
    ring
  have hcell : ∀ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u =
        ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u :=
    fun B _ => setLIntegral_congr Ioo_ae_eq_Ioc
  rw [Finset.sum_congr rfl hcell, combinatorics_graph_prop_lem_824, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hz : ∀ a, a ≤ 4 * μ / m →
      ∫⁻ u in Ioc 0 a, contSumZmodDef m (j * μ) u = 0 := by
    intro a ha
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (fun u hu => convex_measure_eq_zero_lem_1108 hm0 hμ hj hu.1 (hu.2.trans ha))]
    simp
  rcases Nat.eq_zero_or_pos B₁ with h0 | hpos
  · subst h0
    have : μ / 2 ≤ 4 * μ / m := by
      rw [hm]
      norm_num
      linarith
    rw [hz _ this]
    simp
  · have h1 : (0 : ℝ) ≤ 4 * μ / m := by positivity
    have h2 : 4 * μ / m ≤ (2 * (B₁ : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      have : (1 : ℝ) ≤ B₁ := by exact_mod_cast hpos
      nlinarith
    rw [← h_le_hyp_1738, ← Ioc_union_Ioc_eq_Ioc h1 h2,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hz _ le_rfl, zero_add,
      sum_integral_mem_lem_4 _ hm0 hμ                   hpos]

theorem log_integral_eq_lem_26 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) :
    ∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), u⁻¹ = Real.log (1 + 1 / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ha : 0 < 2 * B * μ / m := by positivity
  have hab : 2 * B * μ / m ≤ (2 * B + 2) * μ / m := by gcongr; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (by positivity)]
  congr 1
  field_simp

end AnalyticZeroFree.WittSubspaceNs8
