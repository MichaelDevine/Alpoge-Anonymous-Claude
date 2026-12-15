module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureIffPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

variable {x x' : FilteredRingGrading L}

theorem polynomial_rings_iff_lem_330 (h : ConvexMeasureShiftNs x x') (z : FilteredRingGrading L) : WittSubspacePointsNs4 x x' z ↔ tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' = 0 := by
  set d : ℝ → ℝ := fun a => tensorLiouvilleDef_126 (propIndicator (z.step a)) x + tensorLiouvilleDef_126 (propIndicator (z.step a)) x'
  have e : (fun a => tensorLiouvilleDef_126 (propIndicator (z.step a)) x - (if a ≤ 0 then x.integrable_integral_eq_of_tendsto_lem else 0)) +
      (fun a => tensorLiouvilleDef_126 (propIndicator (z.step a)) x' - if a ≤ 0 then x'.integrable_integral_eq_of_tendsto_lem else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, convex_measure_eq_lem_1580 h]; split_ifs <;> ring
  have hi : Integrable d := ((integrable_le_lem_10 z x).add (integrable_le_lem_10 z x')).congr e
  have he : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' = ∫ a, d a := by
    rw [integrable_integral_le_lem_6 z x, integrable_integral_le_lem_6 z x',
      ← integral_add (integrable_le_lem_10 z x) (integrable_le_lem_10 z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact convex_measure_eq_of_tendsto_lem_6 (convex_measure_eq_of_integrable_integral_lem_10 hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => convex_measure_le_lem_3018 h _) (by simp [h0]))
      ((tendsto_lt_lem_10 z x a).add (tendsto_lt_lem_10 z x' a)) tendsto_const_nhds

private theorem integrable_integral_eq_lem_2 (x x' : FilteredRingGrading L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrable_le_lem_4 S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (integrable_le_lem_4 S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [integral_le_lem_134 S x, integral_le_lem_134 S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem convex_measure_eq_lem_7332 (h : ConvexMeasureShiftNs x x') (S : L) {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (convex_measure_eq_lem_2380 h ha).inf_eq_bot.le)
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, CoreArithmeticExtendNs4.val_bot] at this
  linarith

theorem convex_measure_iff_lem_32 (h : ConvexMeasureShiftNs x x') (S : L) :
    ConvexMeasureShiftNs2 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := integrable_integral_eq_lem_2 x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [abs_eq_zero_lem_200 x] with a ha
    linarith [convex_measure_eq_lem_7332 h S ha, ConvexMeasureNs2062.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold ConvexMeasureShiftNs2
  rw [he]
  constructor
  · intro h0 a
    have hae := convex_measure_eq_of_integrable_integral_lem_10 hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine convex_measure_le_of_tendsto_lem_30 (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendsto_lt_lem_2 S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := ConvexMeasureNs2062.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro core_arithmetic_eq_lem_15176
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (core_arithmetic_eq_lem_15176 a)))

theorem convex_measure_iff_lem_22 (h : ConvexMeasureShiftNs x x') (S : L) : ConvexMeasureShiftNs2 x x' S ↔
    ∀ a, x.schemes_curves_eq_lem_2 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have core_arithmetic_eq_lem_15176 := (convex_measure_iff_lem_32 h S).1 hS a
    rw [← convex_measure_eq_lem_7332 h S ha] at core_arithmetic_eq_lem_15176
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (ConvexMeasureNs2062.strict hlt).not_ge core_arithmetic_eq_lem_15176).symm
  · intro hS
    refine ((integrable_integral_eq_lem_2 x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [abs_eq_zero_lem_200 x] with a ha
    rw [← convex_measure_eq_lem_7332 h S ha, ← hS a ha, sub_self]; rfl

theorem convex_measure_prop_lem_1740 (h : ConvexMeasureShiftNs x x') {S T : L} (hS : ConvexMeasureShiftNs2 x x' S)
    (hT : ConvexMeasureShiftNs2 x x' T) : ConvexMeasureShiftNs2 x x' (S ⊔ T) ∧ ConvexMeasureShiftNs2 x x' (S ⊓ T) := by
  have h1 := convex_measure_le_lem_316 x S T
  have h2 := convex_measure_le_lem_316 x' S T
  have h3 := convex_measure_le_lem_3018 h (propIndicator (S ⊔ T))
  have h4 := convex_measure_le_lem_3018 h (propIndicator (S ⊓ T))
  unfold ConvexMeasureShiftNs2 at *
  constructor <;> linarith

theorem abs_subset_lem_22 (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs2 x x' ⊥ ∧ ConvexMeasureShiftNs2 x x' ⊤ ∧
    SupClosed {S | ConvexMeasureShiftNs2 x x' S} ∧ InfClosed {S | ConvexMeasureShiftNs2 x x' S} ∧
    ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {S | ConvexMeasureShiftNs2 x x' S} ⊆ {S | ConvexMeasureShiftNs2 x x' S} := by
  refine ⟨(convex_measure_iff_lem_22 h ⊥).2 fun a _ => by simp,
    (convex_measure_iff_lem_22 h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (convex_measure_eq_lem_2380 h ha).sup_eq_top],
    fun S hS T hT => (convex_measure_prop_lem_1740 h hS hT).1, fun S hS T hT => (convex_measure_prop_lem_1740 h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | ConvexMeasureShiftNs2 x x' S}, ConvexMeasureNs2062.convexMeasureDef_34 S b < ε at hS
  show tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator S) x'| ≤ (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : tensorLiouvilleDef_126 (propIndicator T) x + tensorLiouvilleDef_126 (propIndicator T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (convex_measure_eq_zero_lem_728 x)
    have := mul_le_mul_of_nonneg_left hs (convex_measure_eq_zero_lem_728 x')
    obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_lem_810 S T x)
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_le.1 (abs_le_lem_810 S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem convex_measure_prop_lem_1284 (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hφ' : ConvexMeasureNs412 fun a => -φ (-a))
    {S : L} (hS : ConvexMeasureShiftNs2 x x' S) : ConvexMeasureShiftNs2 (FilteredRingGrading.comp φ hφ x) (FilteredRingGrading.comp _ hφ' x') S := by
  rw [convex_measure_iff_lem_32 (convex_measure_prop_lem_830 h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases core_arithmetic_eq_lem_7230 : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (core_arithmetic_eq_lem_7230 b))))]
      linarith [convex_measure_le_lem_4022 (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [convex_measure_le_lem_4022 (S ⊓ A)]
    push Not at core_arithmetic_eq_lem_7230 hnone
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := core_arithmetic_eq_lem_7230
    obtain ⟨mvpoly_poly_eq_lem_1986, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨matrix_linear_eq_lem_4104, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have core_arithmetic_eq_lem_15176 := (convex_measure_iff_lem_32 h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (convex_measure_le_of_tendsto_lem_30 (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((tendsto_lt_lem_2 S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [core_arithmetic_eq_lem_15176 c, ConvexMeasureNs2062.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [ConvexMeasureNs2062.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (convex_measure_le_of_tendsto_lem_30 (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendsto_lt_lem_2 S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨mvpoly_poly_eq_lem_1986, hb1⟩ (show t < -c by linarith)
        have := core_arithmetic_eq_lem_15176 (-c)
        rw [neg_neg] at this
        linarith [ConvexMeasureNs2062.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [ConvexMeasureNs2062.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [abs_le_lem_2240, abs_le_lem_2240]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
