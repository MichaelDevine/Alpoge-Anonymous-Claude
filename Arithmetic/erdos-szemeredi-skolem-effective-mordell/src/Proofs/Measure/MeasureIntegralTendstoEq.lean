module

public import Proofs.Measure.MeasureIntegralTendsto3
public import Proofs.Measure.MeasurableMeasureIntegrableEq13
public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440

namespace aux_sym_740
variable {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} {R R' : ℝ}

theorem aux_lem_27591 (h : aux_sym_740 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem aux_sym_1710 (h : aux_sym_740 x R) (hR : R ≤ R') : aux_sym_740 x R' :=
  ⟨h.aux_lem_27591 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem aux_sym_189 (h : aux_sym_740 x R) (hm : aux_sym_127 L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [aux_sym_127, h₁, aux_sym_7861.val_bot] at hm
  exact zero_ne_one hm

theorem aux_decl_133 (A : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_740 (x.aux_decl_133 A) A :=
  ⟨by simp [aux_sym_7525], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [aux_sym_7525, this, ha.not_ge]⟩

theorem aux_lem_32987 (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) : aux_sym_740 (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [aux_lem_27740, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.aux_lem_27591 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [aux_lem_27740, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem aux_le_lem_6314 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.aux_sym_4249.aux_sym_1256.aux_le_lem_3295 {δ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) (a : ℝ) :
    (x.aux_decl_82 δ 0 hδ).step a ≤ x.step a := x.anti (aux_le_lem_6314 hδ a)

theorem aux_decl_82 (h : aux_sym_740 x R) {δ : ℝ} (hδ : 0 < δ) : aux_sym_740 (x.aux_decl_82 δ 0 hδ) (R + δ) := by
  refine ⟨h.aux_lem_27591 ?_, fun a ha => le_bot_iff.1 ((aux_le_lem_3295 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem aux_lem_13000 (h : aux_sym_740 x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.aux_decl_82 δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [aux_eq_lem_12189]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.aux_lem_27591 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem aux_eq_lem_11018 (h : aux_sym_740 x R) (hR : 0 ≤ R) (S : L) :
    aux_sym_6129 x (aux_sym_294 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [integral_eq_lem_85 hR h.1 h.2, aux_eq_lem_8348, aux_eq_lem_4130]
  ring

end aux_sym_740

variable {L : Type*} [aux_sym_7861 L]

theorem measure_lem_11 (x : aux_sym_6440 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => AuxStruct315.aux_sym_5520 (inf_le_inf_right S (x.anti h))

theorem measure_lem_20 (x : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => AuxStruct315.aux_sym_5520 (x.anti h)

theorem aux_le_lem_9710 {x x' y y' : aux_sym_6440 L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [aux_lem_27740, aux_lem_27740]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_dist_le_lem_5 {x y : aux_sym_6440 L} {R : ℝ} (hm : aux_sym_127 L = 1) (hR : 0 ≤ R) (hx : aux_sym_740 x R)
    (hy : aux_sym_740 y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := dist_le_lem_5 (aux_sym_294 (⊤ : L)) y x
  have hn : aux_sym_2804 (aux_sym_294 (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (aux_sym_6881 _) zero_le_one, aux_eq_lem_10643, one_pow, ← hm, aux_sym_127]
  rw [hn, one_mul, aux_sym_876 _ y, aux_sym_876 _ x, hx.aux_eq_lem_11018 hR, hy.aux_eq_lem_11018 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (measure_lem_20 y _ _) (measure_lem_20 x _ _)]
  linarith

theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun n : ℕ => x.aux_decl_133 n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.aux_decl_3) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.aux_decl_3)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (aux_lem_10232 x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← integral_dist_eq_of_nnreal_lem, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem continuous_lem_206 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : X) : Continuous (aux_sym_6129 x) := by
  unfold aux_sym_6129 aux_sym_2804
  fun_prop

private theorem eq_of_nnreal_lem_400 (x : aux_sym_6440 L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.aux_decl_133 A).step a = x.step a := by
  rw [abs_lt] at h
  rw [aux_sym_7525, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_eq_lem_108 (y : aux_sym_6440 L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem aux_le_lem_3973 (x : aux_sym_6440 L) (a : ℝ) : a * val (x.step a) ≤ aux_sym_6129 (aux_sym_294 (x.step a)) x := by
  refine ge_of_tendsto (((continuous_lem_206 _).tendsto x).comp (tendsto_nhds_lem_256 x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.aux_decl_133 n
  have hy : aux_sym_740 y n := aux_sym_740.aux_decl_133 n x
  have e : x.step a = y.step a := (eq_of_nnreal_lem_400 x (by simpa using hn)).symm
  have h₁ := integral_eq_lem_108 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => aux_sym_10201 _
  rw [Function.comp, aux_sym_876, e, hy.aux_eq_lem_11018 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (measure_lem_11 y _ _ a) (measure_lem_11 y _ a _)]
  linarith

theorem aux_le_lem_6482 (x : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 ⊤) x - aux_sym_6129 (aux_sym_294 (x.step a)) x ≤ a * (aux_sym_127 L - val (x.step a)) := by
  refine le_of_tendsto ((((continuous_lem_206 _).sub (continuous_lem_206 _)).tendsto x).comp (tendsto_nhds_lem_256 x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.aux_decl_133 n
  have hy : aux_sym_740 y n := aux_sym_740.aux_decl_133 n x
  have e : x.step a = y.step a := (eq_of_nnreal_lem_400 x (by simpa using hn)).symm
  have h₁ := integral_eq_lem_108 y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * aux_sym_127 L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (measure_lem_11 y ⊤ _ _)
      (intervalIntegrable_const (c := aux_sym_127 L)) fun _ _ => aux_sym_630 _
  rw [Function.comp, Pi.sub_apply, aux_sym_876, aux_sym_876 _ y, e, hy.aux_eq_lem_11018 n.cast_nonneg, hy.aux_eq_lem_11018 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (measure_lem_11 y ⊤ _ a) (measure_lem_11 y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (measure_lem_11 y (y.step a) _ a) (measure_lem_11 y (y.step a) a _)]
  change _ - n * aux_sym_127 L - _ ≤ _
  linarith

end aux_sym_4249.aux_sym_1256
