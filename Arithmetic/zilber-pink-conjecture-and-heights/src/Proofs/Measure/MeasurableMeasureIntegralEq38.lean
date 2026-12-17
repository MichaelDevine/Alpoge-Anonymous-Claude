module

public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440

namespace aux_sym_740
variable {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} {R R' : ℝ}

theorem aux_lem_27591 (h : aux_sym_740 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem aux_sym_1710 (h : aux_sym_740 x R) (hR : R ≤ R') : aux_sym_740 x R' :=
  ⟨h.aux_lem_27591 (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem aux_sym_189 (h : aux_sym_740 x R) (hm : aux_sym_127 L = 1) : 0 ≤ R := by
  by_contra! hR
  have : aux_sym_127 L = 0 := by rw [aux_sym_127, ← h.1, h.2 (-R) (by linarith), aux_sym_7861.val_bot]
  linarith

theorem aux_decl_133 (A : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_740 (x.aux_decl_133 A) A := by
  refine ⟨by simp [aux_sym_7525], fun a ha => ?_⟩
  simp [aux_sym_7525, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem aux_lem_32987 (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) : aux_sym_740 (x ⊞₂ y) (2 * R) := by
  simp only [aux_sym_740, aux_eq_lem_9201, aux_eq_lem_6176]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.aux_lem_27591 (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem aux_le_lem_6314 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem aux_lt_lem_551 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.aux_sym_4249.aux_sym_1256.aux_le_lem_3295 {δ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) (a : ℝ) :
    (x.aux_decl_82 δ 0 hδ).step a ≤ x.step a :=
  x.anti (aux_le_lem_6314 hδ a)

theorem aux_decl_82 (h : aux_sym_740 x R) {δ : ℝ} (hδ : 0 < δ) : aux_sym_740 (x.aux_decl_82 δ 0 hδ) (R + δ) := by
  simp only [aux_sym_740, aux_eq_lem_12189]
  exact ⟨h.aux_lem_27591 (by linarith [aux_lt_lem_551 hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [aux_le_lem_6314 hδ a])⟩

theorem aux_lem_13000 (h : aux_sym_740 x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.aux_decl_82 δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [aux_eq_lem_12189]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.aux_lem_27591 h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem aux_eq_lem_11018 (h : aux_sym_740 x R) (hR : 0 ≤ R) (S : L) :
    aux_sym_6129 x (aux_sym_294 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [integral_eq_lem_85 hR h.1 h.2, aux_eq_lem_8348]
  simp only [aux_eq_lem_4130]
  ring

end aux_sym_740

variable {L : Type*} [aux_sym_7861 L]

theorem measure_lem_11 (x : aux_sym_6440 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => AuxStruct315.aux_le_lem_5883 (inf_le_inf_right S (x.anti h))

theorem measure_lem_20 (x : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => AuxStruct315.aux_le_lem_5883 (x.anti h)

theorem aux_le_lem_9710 {x x' y y' : aux_sym_6440 L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [aux_eq_lem_9201, aux_eq_lem_6176]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem integral_dist_le_lem_5 {x y : aux_sym_6440 L} {R : ℝ} (hm : aux_sym_127 L = 1) (hR : 0 ≤ R)
    (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : aux_sym_2804 (aux_sym_294 (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ aux_sym_2804 (aux_sym_294 (⊤ : L))), (aux_eq_lem_10643 (⊤ : L)).trans hm]
  have key := dist_le_lem_5 (aux_sym_294 (⊤ : L)) y x
  rw [aux_sym_876, aux_sym_876 _ x, hy.aux_eq_lem_11018 hR, hx.aux_eq_lem_11018 hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (measure_lem_20 y _ _)
    (measure_lem_20 x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun n : ℕ => x.aux_decl_133 n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.aux_decl_133 n) ^ 2) atTop (𝓝 0) := by
    simp only [integral_dist_eq_of_nnreal_lem, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (aux_lem_10232 x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem continuous_lem_206 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : X) : Continuous (aux_sym_6129 x) := by
  unfold aux_sym_10020.aux_sym_6129 aux_sym_10020.aux_sym_2804
  fun_prop

private theorem integral_indicator_eq_lem_3 (x : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.aux_decl_3 := by
  rw [integral_le_lem_12, aux_eq_lem_8437, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem aux_le_lem_3973 (x : aux_sym_6440 L) (a : ℝ) :
    a * val (x.step a) ≤ aux_sym_6129 (aux_sym_294 (x.step a)) x := by
  rw [integral_indicator_eq_lem_3, ← aux_eq_lem_3850, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((aux_lem_10232 x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem aux_le_lem_6482 (x : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 ⊤) x - aux_sym_6129 (aux_sym_294 (x.step a)) x ≤ a * (aux_sym_127 L - val (x.step a)) := by
  have hi := (aux_lem_10232 x).integrable one_le_two
  rw [aux_eq_lem_4087, aux_eq_lem_2372, one_mul, aux_sym_181, integral_indicator_eq_lem_3,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← aux_eq_lem_10225, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end aux_sym_4249.aux_sym_1256
