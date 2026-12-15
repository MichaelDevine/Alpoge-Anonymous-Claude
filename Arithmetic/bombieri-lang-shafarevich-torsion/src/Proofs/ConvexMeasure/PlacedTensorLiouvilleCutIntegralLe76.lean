module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureCut
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrable
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart28

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2080
open CoreArithmeticNs3666 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {P : Sublattice L} {d : L → ℝ}

theorem integral_le_lem_76 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := integral_le_lem_96 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem integral_eq_lem_46 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, ConvexMeasureNs1010 P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := integral_eq_lem_318 (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => convex_measure_le_lem_2072 (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem convex_measure_eq_zero_lem_340 (x : FilteredRingGrading L) (a : ℝ) : ConvexMeasureNs1010 ⊤ (fun S => tensorLiouvilleDef_126 (propIndicator S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (convex_measure_le_lem_1700 x a S).1⟩

theorem convex_measure_eq_zero_lem_618 (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator ⊥) x = 0 := by rw [convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]

theorem convex_measure_le_lem_2046 (S : L) (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator S) x ≤ norm_integral_eq_of_measurable_lem x * √(val S) := by
  have := abs_le_lem_810 S ⊥ x
  rw [convex_measure_eq_zero_lem_618, sub_zero, ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 bot_le, CoreArithmeticExtendNs4.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

theorem measurable_exp_eq_lem {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    ConvexMeasureRingNs fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have prop_fld_626 : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨prop_fld_626, fun a => le_antisymm (le_iInf₂ fun b hb => prop_fld_626 (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrable_eq_lem_4 prop_fld_626 low high).1, (integrable_eq_lem_4 prop_fld_626 low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : ConvexMeasureCutNs P d) (anti : Antitone s) (max : ∀ a, ConvexMeasureNs1010 P d a (s a)) {R : ℝ} {x : FilteredRingGrading L}
  (hx : ConvexMeasureNs78 x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem convex_measure_le_lem_260 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    tensorLiouvilleDef_126 (propIndicator (s a)) x ≤ d (s a) ∧ tensorLiouvilleDef_126 (propIndicator (s a)) x - tensorLiouvilleDef_126 (propIndicator ⊤) x ≤ d (s a) - d ⊤ := by
  have statement_type_bridge : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv core_arithmetic_eq_lem_15176 => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans core_arithmetic_eq_lem_15176)]
  constructor
  · have e₁ := integral_eq_lem_46 anti max h₂
    have e₂ := integral_eq_lem_46 x.anti (convex_measure_eq_zero_lem_340 x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : tensorLiouvilleDef_126 (propIndicator (s R)) x ≤ R * val (s R) := by
      refine (convex_measure_le_lem_376 _ (y := const R) fun b => ?_).trans_eq (by rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1096, convex_measure_eq_lem_3758])
      rcases le_or_gt b R with h | h
      · rw [convex_measure_lt_lem_302 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [statement_type_bridge a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at h₃
    linarith
  · have e₁ := integral_eq_lem_46 anti max h₁.le
    have e₂ := integral_eq_lem_46 x.anti (convex_measure_eq_zero_lem_340 x) h₁.le
    rw [statement_type_bridge (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

theorem abs_le_lem_1970 (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y) : norm_integral_eq_of_measurable_lem x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, tensorLiouvilleDef_126 (propIndicator (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (convex_measure_le_lem_260 hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, convex_measure_eq_zero_lem_618, hd.bot]
  have neg : ∀ a ≤ 0, tensorLiouvilleDef_126 (propIndicator (x.step a)) x - tensorLiouvilleDef_126 (propIndicator ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (convex_measure_le_lem_260 hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), tensorLiouvilleDef_126 (x.convex_measure_prop_lem δ 0 hδ) x ≤ B * norm_integral_eq_of_measurable_lem (x.convex_measure_prop_lem δ 0 hδ) := fun δ hδ => by
    rw [convex_measure_lt_lem_368]
    refine (convex_measure_le_lem_1812 (convex_measure_eq_zero_lem_618 x) hd.bot (hx.convex_measure_finite_lem_6 hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.convex_measure_finite_lem_6 hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.convex_measure_prop_lem (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (convex_measure_le_lem_3330 _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(mass_2 L)
  have sq : tensorLiouvilleDef_126 x x ≤ B * norm_integral_eq_of_measurable_lem x := le_of_tendsto_of_tendsto'
    (((cont_eq_lem_206.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [convex_measure_eq_zero_lem_266] at sq
  nlinarith [le_abs_self B, convex_measure_eq_zero_lem_728 x, abs_nonneg B]
end Cut

theorem integrable_eq_lem_110 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → FilteredRingGrading L} (hx : ∀ n, norm_integral_eq_of_measurable_lem (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (mass_2 L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have measurable_exp_eq_of_cont_lem_2 : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => convex_measure_le_lem_2072 (ht h)
  have integral_le_of_cont_measurable_lem : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (norm_integral_eq_of_measurable_lem (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hx n) 2)))
  refine ⟨integral_le_of_cont_measurable_lem (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (measurable_exp_eq_of_cont_lem_2 _ (x n).anti))
    (measurable_id.mul (measurable_exp_eq_of_cont_lem_2 _ anti)) (fun a ha => mul_nonneg ha.le (convex_measure_le_lem_4022 _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => integral_le_lem_28 _, ?_⟩
  have neg := integral_le_of_cont_measurable_lem (fun n a => a * (mass_2 L - val ((x n).step (-a)))) (fun a => a * (mass_2 L - val (s (-a))))
    (fun n => measurable_id.mul (((measurable_exp_eq_of_cont_lem_2 _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((measurable_exp_eq_of_cont_lem_2 _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (convex_measure_le_lem_156 _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => integral_le_lem_128 _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : ConvexMeasureCutNs P d) {h : FilteredRingGrading L} (max : ∀ a, ConvexMeasureNs1010 P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem convex_measure_le_lem_2168 {S : L} (hS : S ∈ P) : d S ≤ tensorLiouvilleDef_126 (propIndicator S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => convex_measure_le_lem_2072 (inf_le_inf_left S (h.anti e))
  have convex_measure_eq_lem_368 : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := integral_le_lem_76 (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) convex_measure_eq_lem_368
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (convex_measure_le_lem_2072 inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (convex_measure_le_lem_4022 (S ⊓ h.step n))
    have prop_fld_626 : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, convex_measure_le_lem_4022 S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable prop_fld_626.intervalIntegrable, h₆]
    linarith
  have lim := (((tendsto_eq_lem_144 h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (integrable_le_lem_4 S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← integral_le_lem_134] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem convex_measure_le_lem_176 (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendsto_eq_lem_144 h).sqrt).const_mul (norm_integral_eq_of_measurable_lem h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := integral_eq_lem_46 h.anti max hn
  have e₂ := integral_eq_lem_46 h.anti (convex_measure_eq_zero_lem_340 h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := convex_measure_le_lem_2046 (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (convex_measure_le_lem_4022 (h.step n))
  rw [hd.bot, CoreArithmeticExtendNs4.val_bot] at h₃
  linarith
end Max

theorem convex_measure_le_lem_3524 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (propIndicator S) (convex_measure_eq_zero_lem_768 S) fun a => by rw [convex_measure_le_lem_1502]; split_ifs <;> assumption
  rwa [convex_measure_le_lem_1768 h0, ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), integral_eq_lem_300] at this

theorem ConvexMeasureCutNs.core_arithmetic_eq_lem_13310 (hd : ConvexMeasureCutNs P d) {B : ℝ}
    (hB : ∀ y : FilteredRingGrading L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integralDef_30 d y ≤ B * norm_integral_eq_of_measurable_lem y) :
    ∃ h : FilteredRingGrading L, (∀ S ∈ P, d S ≤ tensorLiouvilleDef_126 (propIndicator S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = tensorLiouvilleDef_126 (propIndicator (h.step a)) h) ∧
      norm_integral_eq_of_measurable_lem h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.matrix_exists_of_card_lem
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → FilteredRingGrading L := fun n => .convexMeasureDef_16 _ (measurable_exp_eq_lem anti left (pos n).le)
  have computable_exists_lem_38 : ∀ n, ConvexMeasureNs78 (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, norm_integral_eq_of_measurable_lem (x n) ≤ |B| := fun n => abs_le_lem_1970 hd anti max (computable_exists_lem_38 n) (mid n) (pos n) hB
  have int := integrable_eq_lem_110 anti norm mid
  let h : FilteredRingGrading L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ tensorLiouvilleDef_126 (propIndicator S) h := fun S hS =>
    convex_measure_le_lem_2168 (h := h) hd max (fun _ => convex_measure_le_lem_3524 hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (convex_measure_le_lem_176 (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.convex_measure_le_lem_8 (n + 1 : ℕ) = x n := fun n => by
    ext a
    rw [convex_measure_le_lem_2954, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendsto_abs_integral_eq_lem_2 h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end ConvexMeasureNs2080
end PlacedTensorLiouville
