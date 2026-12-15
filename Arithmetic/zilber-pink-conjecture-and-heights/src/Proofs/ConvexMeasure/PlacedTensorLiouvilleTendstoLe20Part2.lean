module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L : Type*} [Lattice L] [ConvexMeasureNs2062 L]

theorem tendsto_le_lem_20 (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by
  have := core_arithmetic_le_lem_3852 (le_sup_left : a ≤ a ⊔ b)
  simp only [rel, convexMeasureDef_34]; linarith

theorem sum_le_lem_888 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (convex_measure_le_lem_306 _ _ _).trans (by linarith)
end ConvexMeasureNs2062

namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

structure ConvexMeasureNs78 (x : FilteredRingGrading L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem convex_measure_prop_lem_1338 (x : FilteredRingGrading L) (R : ℝ≥0) : ConvexMeasureNs78 (x.convex_measure_le_lem_8 R) R := by
  refine ⟨fun a ha => by simp [convex_measure_le_lem_2954, ha], fun a ha => ?_⟩
  have h0 : (0 : ℝ) ≤ R := R.2
  simp [convex_measure_le_lem_2954, show ¬a ≤ -(R : ℝ) by linarith, show ¬a ≤ (R : ℝ) by linarith]

theorem convex_measure_exists_lem_12 {x : FilteredRingGrading L} (hx : (range x.step).Finite) (a : ℝ) :
    ∃ b < a, x.step b = x.step a := by
  obtain ⟨m, hm⟩ := (hx.subset (image_subset_range x.step (Iio a))).exists_minimal
    (nonempty_Iio.image _)
  obtain ⟨b₀, hb₀, rfl⟩ := hm.prop
  refine ⟨b₀, hb₀, le_antisymm ?_ (x.anti hb₀.le)⟩
  rw [x.left a]
  exact le_iInf₂ fun b hb => (le_total b b₀).elim (fun h => x.anti h)
    fun h => hm.le_of_le ⟨b, hb, rfl⟩ (x.anti h)

theorem integrable_eq_lem_4 {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (mass_2 L - val (s a))) (Iio 0) := by
  have core_arithmetic_eq_lem_15176 : Antitone fun a => val (s a) := fun a b h => core_arithmetic_le_lem_3852 (anti h)
  have hw : Monotone fun a => mass_2 L - val (s a) := fun a b h => sub_le_sub_left (core_arithmetic_eq_lem_15176 h) _
  constructor
  · have h1 : IntegrableOn (fun a => a * val (s a)) (Icc 0 |R|) :=
      ((core_arithmetic_eq_lem_15176.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * val (s a)) (Ioi |R|) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [high a ((le_abs_self R).trans_lt ha), CoreArithmeticExtendNs4.val_bot]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun a ha => (le_or_gt a |R|).imp (fun h => ⟨ha.le, h⟩) id
  · have h1 : IntegrableOn (fun a => a * (mass_2 L - val (s a))) (Icc (-|R|) 0) :=
      ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * (mass_2 L - val (s a))) (Iio (-|R|)) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [low a (ha.le.trans (neg_le_neg (le_abs_self R))), mass_2]) measurableSet_Iio
    exact (h1.union h2).mono_set fun a ha => (le_or_gt (-|R|) a).imp (fun h => ⟨h, ha.le⟩) id

theorem convex_measure_eq_of_mono_lem_4 {x : FilteredRingGrading L} (hx : (range x.step).Finite) {R : ℝ} (hR : ConvexMeasureNs78 x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : ConvexMeasureRingNs fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  obtain ⟨hp, hn⟩ := integrable_eq_lem_4 anti low high
  refine ⟨anti, fun a => ?_, ?_, ?_, hp, hn⟩
  · obtain ⟨b, hb, e⟩ := convex_measure_exists_lem_12 hx a
    exact le_antisymm (le_iInf₂ fun c hc => anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e))
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (low _ le_rfl).ge)
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (high _ (by linarith)).le)

theorem convex_measure_le_lem_2512 {x y : FilteredRingGrading L} {R ε : ℝ} (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    coeffAbsSumDef x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  unfold coeffAbsSumDef
  by_cases norm_le_lem_480 : r ≤ 2 * R
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, norm_le_lem_480⟩)]
    have key : ∀ a, rel (x.step a) (y.step (a - r)) ≤ (Ioc (-R) R).indicator (fun _ => ε) a := by
      intro a
      by_cases ha : a ∈ Ioc (-R) R
      · rw [indicator_of_mem ha]
        exact (convex_measure_le_lem_3936 _ (y.anti (by linarith))).trans (h a)
      · rw [indicator_of_notMem ha]
        rcases not_and_or.1 ha with ha | ha
        · rw [hx.low a (not_lt.1 ha), hy.low (a - r) (by linarith [not_lt.1 ha])]; simp [rel]
        · rw [hx.high a (not_le.1 ha)]; simp [rel]
    calc ∫ a, rel (x.step a) (y.step (a - r)) ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a :=
          integral_mono_of_nonneg (Eventually.of_forall fun a => convex_measure_le_lem_3808 _ _)
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc) (Eventually.of_forall key)
      _ = 2 * R * ε := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  · rw [indicator_of_notMem (fun hm => norm_le_lem_480 hm.2)]
    have : ∀ a, rel (x.step a) (y.step (a - r)) = 0 := by
      intro a
      rcases le_or_gt a R with ha | ha
      · rw [hy.low (a - r) (by linarith)]; simp [rel]
      · rw [hx.high a ha]; simp [rel]
    simp [this]

theorem convex_measure_le_lem_4006 (x y : FilteredRingGrading L) (r : ℝ) : 0 ≤ coeffAbsSumDef x y r :=
  integral_nonneg fun _ => convex_measure_le_lem_3808 _ _

theorem witt_subspace_le_lem_242 {x y : FilteredRingGrading L} {R ε : ℝ} (hR : 0 ≤ R) (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hg : ∀ r ∈ Ioi (0 : ℝ),
      coeffAbsSumDef x y r + coeffAbsSumDef y x r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r := by
    intro r hr
    have h1 := convex_measure_le_lem_2512 hx hy h hr
    have h2 := convex_measure_le_lem_2512 hy hx h' hr
    simp only [indicator_apply] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  have hI : ∫ r in Ioi (0 : ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r) ≤ 8 * R ^ 2 * ε := by
    calc ∫ r in Ioi (0 : ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r)
        ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun r => add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _))
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg))
      _ = 8 * R ^ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
            setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  rw [integral_eq_lem_128]
  exact Real.sqrt_le_sqrt (by linarith)

theorem tendsto_abs_integral_eq_lem_2 (x : FilteredRingGrading L) : Tendsto (fun n : ℕ => dist x (x.convex_measure_le_lem_8 n)) atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.1 ((tendsto_abs_integral_eq_lem x).comp tendsto_natCast_atTop_atTop)).congr
    fun _ => dist_comm _ _

theorem convex_measure_finite_lem_16 (x : FilteredRingGrading L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 R).step).Finite := by
  refine ((((Set.finite_Icc ⌈(-(R : ℝ) - θ) / δ⌉ ⌈((R : ℝ) - θ) / δ⌉).image
    fun k : ℤ => x.step (θ + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [convex_measure_le_lem_2954, convex_measure_eq_lem_5548]
  split_ifs with h1 h2
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

theorem convex_measure_exists_lem_16 (x : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : FilteredRingGrading L) (R : ℝ≥0), (range y.step).Finite ∧ ConvexMeasureNs78 y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_abs_integral_eq_lem_2 x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hm : 0 ≤ √(mass_2 L) := Real.sqrt_nonneg _
  have hδ : 0 < ε / (2 * (√(mass_2 L) + 1)) := by positivity
  refine ⟨(x.convex_measure_prop_lem _ 0 hδ).convex_measure_le_lem_8 n, n, convex_measure_finite_lem_16 x 0 hδ n, convex_measure_prop_lem_1338 _ _, ?_⟩
  have h1 := convex_measure_le_lem_3330 (θ := 0) hδ x
  have h2 : dist (x.convex_measure_le_lem_8 n) ((x.convex_measure_prop_lem _ 0 hδ).convex_measure_le_lem_8 n) ≤ dist x (x.convex_measure_prop_lem _ 0 hδ) := by
    simpa using (abs_integral_eq_lem_10 (L := L) (n : ℝ≥0)).dist_le_mul x (x.convex_measure_prop_lem _ 0 hδ)
  have h3 : ε / (2 * (√(mass_2 L) + 1)) * √(mass_2 L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [dist_triangle x (x.convex_measure_le_lem_8 n) ((x.convex_measure_prop_lem _ 0 hδ).convex_measure_le_lem_8 n)]

theorem mono_le_lem_40 {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, convexMeasureDef_34 a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  set η := ε / (s.card + 1) with h_step_hyp_62146
  have hη : 0 < η := by positivity
  have h_sum_le_hyp_80 : η ≤ ε := div_le_self hε.le (by linarith [(s.card.cast_nonneg : (0 : ℝ) ≤ s.card)])
  choose g h_step_hyp_11302 hgd using fun a => dense a η hη
  let g' : L → L := fun t => if t = ⊥ then ⊥ else if t = ⊤ then ⊤ else g t
  have h_step_hyp_20514 : g' ⊥ = ⊥ := by simp [g']
  have h_step_hyp_51280 : g' ⊤ = ⊤ := by by_cases h : (⊤ : L) = ⊥ <;> simp [g', h]
  have hg' : ∀ t, g' t ∈ 𝒟 ∧ convexMeasureDef_34 t (g' t) < η := by
    intro t; simp only [g']; split_ifs with h1 h2
    exacts [⟨bot, by simp [h1, convexMeasureDef_34, hη]⟩, ⟨top, by simp [h2, convexMeasureDef_34, hη]⟩, ⟨h_step_hyp_11302 t, hgd t⟩]
  let f : L → L := fun a => (s.filter (· ≤ a)).sup g'
  have hmono : Monotone f := fun a b hab => Finset.sup_mono fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hab⟩
  have ftop : f ⊤ = ⊤ :=
    eq_top_iff.2 (h_step_hyp_51280.ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_top⟩)))
  have mvpoly_poly_eq_lem_1210 : f ⊥ = ⊥ := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun t ht => ?_
    rw [le_bot_iff.1 (Finset.mem_filter.1 ht).2, h_step_hyp_20514]
  refine ⟨f, hmono, ftop, mvpoly_poly_eq_lem_1210, fun a => Finset.sup_induction (p := (· ∈ 𝒟)) bot sup
    fun t _ => (hg' t).1, fun a ha => ⟨?_, ?_⟩⟩
  · calc rel a (f a) ≤ rel a (g' a) :=
          convex_measure_le_lem_3936 _ (Finset.le_sup (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ convexMeasureDef_34 a (g' a) := tendsto_le_lem_20 _ _
      _ ≤ ε := ((hg' a).2.trans_le h_sum_le_hyp_80).le
  · calc rel (f a) a ≤ ∑ t ∈ s.filter (· ≤ a), rel (g' t) a := sum_le_lem_888 _ _ _
      _ ≤ ∑ t ∈ s.filter (· ≤ a), η := Finset.sum_le_sum fun t ht =>
          ((convex_measure_le_lem_3936 _ (Finset.mem_filter.1 ht).2).trans (tendsto_le_lem_20 _ _)).trans
            (by rw [convex_measure_le_lem_2826]; exact (hg' t).2.le)
      _ ≤ (s.card + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) hη.le
      _ = ε := by rw [h_step_hyp_62146, mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)]

theorem abs_mem_lem_246 {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, convexMeasureDef_34 a b < ε) :
    Dense {y : FilteredRingGrading L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨z, R, hz, h_mem_hyp_2100, hxz⟩ := convex_measure_exists_lem_16 x (half_pos hε)
  set ε' := ε ^ 2 / (128 * ((R : ℝ) ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have htop : ⊤ ∈ hz.toFinset := hz.mem_toFinset.2 ⟨-R, h_mem_hyp_2100.low _ le_rfl⟩
  obtain ⟨f, hf, scheme_eq_lem_284, fb, h_step_hyp_54208, matrix_eq_lem_1888⟩ := mono_le_lem_40 top bot sup dense hz.toFinset htop hε'0
  let y : FilteredRingGrading L := convexMeasureDef_16 _ (convex_measure_eq_of_mono_lem_4 hz h_mem_hyp_2100 hf scheme_eq_lem_284 fb)
  have hyR : ConvexMeasureNs78 y R := ⟨fun a ha => (congrArg f (h_mem_hyp_2100.low a ha)).trans scheme_eq_lem_284,
    fun a ha => (congrArg f (h_mem_hyp_2100.high a ha)).trans fb⟩
  have sum_ne_zero_of_abs_lem : ∀ a, rel (z.step a) (y.step a) ≤ ε' ∧ rel (y.step a) (z.step a) ≤ ε' :=
    fun a => matrix_eq_lem_1888 _ (hz.mem_toFinset.2 ⟨a, rfl⟩)
  have hzy := witt_subspace_le_lem_242 R.2 h_mem_hyp_2100 hyR (fun a => (sum_ne_zero_of_abs_lem a).1) (fun a => (sum_ne_zero_of_abs_lem a).2)
  have hs : √(16 * (R : ℝ) ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ε), sq_pos_of_pos hε]
  refine ⟨y, ?_, ?_, fun a => h_step_hyp_54208 _⟩
  · rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle x z y, hzy.trans_lt hs]
  · exact (hz.image f).subset (range_subset_iff.2 fun a => ⟨z.step a, ⟨a, rfl⟩, rfl⟩)

theorem convex_measure_mem_lem_232 (x y : FilteredRingGrading L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  rw [convex_measure_prop_lem_1492]
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, sInf_image⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, sSup_range⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self a) (mem_range_self _)

theorem convex_measure_finite_lem_4 {x y : FilteredRingGrading L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  (((hx.image2 _ hy).powerset.image _).powerset.image _).subset
    (range_subset_iff.2 (convex_measure_mem_lem_232 x y))

theorem convex_measure_mem_lem_302 {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : FilteredRingGrading L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have hI : (image2 (· ⊓ ·) (range x.step) (range y.step)).Finite := hx.image2 _ hy
  have h_step_hyp_45164 : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} ((finite_singleton _).insert _)
      (by rintro _ (rfl | rfl); exacts [hx' a, hy' b])
  obtain ⟨T, hT, e⟩ := convex_measure_mem_lem_232 x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht => ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans h_step_hyp_45164)

end FilteredRingGrading

end PlacedTensorLiouville
