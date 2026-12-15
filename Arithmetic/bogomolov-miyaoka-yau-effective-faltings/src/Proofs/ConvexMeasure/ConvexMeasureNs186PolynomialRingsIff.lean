module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureIff

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

variable {x x' : FilteredRingGrading L}

theorem polynomial_rings_iff_lem_330 (h : ConvexMeasureShiftNs x x') (z : FilteredRingGrading L) : WittSubspacePointsNs4 x x' z ↔ tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' = 0 := by
  have split : ∀ a, (tensorLiouvilleDef_126 (propIndicator (z.step a)) x - if a ≤ 0 then x.integrable_integral_eq_of_tendsto_lem else 0) +
      (tensorLiouvilleDef_126 (propIndicator (z.step a)) x' - if a ≤ 0 then x'.integrable_integral_eq_of_tendsto_lem else 0) =
      tensorLiouvilleDef_126 (propIndicator (z.step a)) x + tensorLiouvilleDef_126 (propIndicator (z.step a)) x' := fun a => by
    rw [convex_measure_eq_lem_1580 h]
    split_ifs <;> ring
  have int : Integrable fun a => tensorLiouvilleDef_126 (propIndicator (z.step a)) x + tensorLiouvilleDef_126 (propIndicator (z.step a)) x' :=
    ((integrable_le_lem_10 z x).add (integrable_le_lem_10 z x')).congr (.of_forall split)
  have artin_galois_le_lem_2976 : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' = ∫ a, (tensorLiouvilleDef_126 (propIndicator (z.step a)) x + tensorLiouvilleDef_126 (propIndicator (z.step a)) x') := by
    rw [integrable_integral_le_lem_6 z x, integrable_integral_le_lem_6 z x', ← integral_add (integrable_le_lem_10 z x) (integrable_le_lem_10 z x')]
    simp only [split]
  rw [artin_galois_le_lem_2976]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := convex_measure_eq_of_integrable_integral_lem_10 int (integrable_zero ..) (.of_forall fun a => convex_measure_le_lem_3018 h _) (by simp [e])
  exact convex_measure_eq_of_tendsto_lem_6 ae ((tendsto_lt_lem_10 z x a).add (tendsto_lt_lem_10 z x' a))
    tendsto_const_nhds

private theorem integrable_integral_eq_lem_2 (x x' : FilteredRingGrading L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    tensorLiouvilleDef_126 (propIndicator S) x + tensorLiouvilleDef_126 (propIndicator S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_le_lem_4 S x
  have convex_measure_eq_lem_2568 := (integrable_le_lem_4 S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add convex_measure_eq_lem_2568).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int convex_measure_eq_lem_2568, integral_le_lem_134, integral_le_lem_134,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem convex_measure_eq_lem_7332 (h : ConvexMeasureShiftNs x x') (S : L) {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30, ← inf_inf_distrib_left, (convex_measure_eq_lem_2380 h ha).inf_eq_bot, inf_bot_eq, CoreArithmeticExtendNs4.val_bot, add_zero]

theorem convex_measure_iff_lem_32 (h : ConvexMeasureShiftNs x x') (S : L) :
    ConvexMeasureShiftNs2 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := integrable_integral_eq_lem_2 x x' S
  refine ⟨fun k a => ?_, fun k => (convex_measure_le_lem_3018 h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [abs_eq_zero_lem_200 x] with b hb
    rw [← convex_measure_eq_lem_7332 h S hb]
    exact sub_nonpos.2 (convex_measure_le_lem_2072 (sup_le inf_le_left inf_le_left))
  have ae := convex_measure_eq_of_integrable_integral_lem_10 int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine convex_measure_le_of_tendsto_lem_30 ?_ tendsto_const_nhds ((tendsto_lt_lem_2 S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := convex_measure_le_lem_2072 (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem convex_measure_iff_lem_22 (h : ConvexMeasureShiftNs x x') (S : L) : ConvexMeasureShiftNs2 x x' S ↔
    ∀ a, x.schemes_curves_eq_lem_2 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (convex_measure_le_lem_3018 h _).antisymm ?_⟩
  · refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le inf_le_left inf_le_left) ?_).symm
    rw [convex_measure_eq_lem_7332 h S ha]
    exact (convex_measure_iff_lem_32 h S).1 k a
  · rw [(integrable_integral_eq_lem_2 x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [abs_eq_zero_lem_200 x] with a ha
    rw [← convex_measure_eq_lem_7332 h S ha, ← k a ha, sub_self]
    rfl

theorem convex_measure_prop_lem_1740 (h : ConvexMeasureShiftNs x x') {S T : L} (hS : ConvexMeasureShiftNs2 x x' S) (hT : ConvexMeasureShiftNs2 x x' T) :
    ConvexMeasureShiftNs2 x x' (S ⊔ T) ∧ ConvexMeasureShiftNs2 x x' (S ⊓ T) := by
  have h₁ := convex_measure_le_lem_316 x S T
  have h₂ := convex_measure_le_lem_316 x' S T
  have h₃ := convex_measure_le_lem_3018 h (propIndicator (S ⊔ T))
  have h₄ := convex_measure_le_lem_3018 h (propIndicator (S ⊓ T))
  simp only [ConvexMeasureShiftNs2] at *
  constructor <;> linarith

theorem abs_subset_lem_22 (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs2 x x' ⊥ ∧ ConvexMeasureShiftNs2 x x' ⊤ ∧
    SupClosed {S | ConvexMeasureShiftNs2 x x' S} ∧ InfClosed {S | ConvexMeasureShiftNs2 x x' S} ∧
    ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {S | ConvexMeasureShiftNs2 x x' S} ⊆ {S | ConvexMeasureShiftNs2 x x' S} := by
  refine ⟨by simp [ConvexMeasureShiftNs2, convex_measure_eq_zero_lem_478], by simp [ConvexMeasureShiftNs2, convex_measure_eq_lem_2104, convex_measure_eq_lem_1580 h],
    fun _ hS _ hT => (convex_measure_prop_lem_1740 h hS hT).1, fun _ hS _ hT => (convex_measure_prop_lem_1740 h hS hT).2, fun S hS => ?_⟩
  refine (closed_abs_eq_zero_lem_2 x x').closure_subset (a := propIndicator S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨propIndicator T, hT, by rwa [sqrt_abs_le_lem_14, Real.sqrt_lt' hε]⟩

private theorem convex_measure_le_lem_2910 (h : ConvexMeasureShiftNs x x') {S A B : L} (hS : ConvexMeasureShiftNs2 x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (convex_measure_le_lem_2072 (inf_le_inf_left S hA)) _)
  refine convex_measure_le_of_tendsto_lem_30 (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_lt_lem_2 S x t).add_const _)
  exact ((convex_measure_iff_lem_32 h S).1 hS c).trans (add_le_add_right (convex_measure_le_lem_2072 (inf_le_inf_left S (hB c hc))) _)

theorem convex_measure_prop_lem_1284 (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hφ' : ConvexMeasureNs412 fun a => -φ (-a))
    {S : L} (hS : ConvexMeasureShiftNs2 x x' S) : ConvexMeasureShiftNs2 (FilteredRingGrading.comp φ hφ x) (FilteredRingGrading.comp _ hφ' x') S := by
  refine (convex_measure_iff_lem_32 (convex_measure_prop_lem_830 h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (FilteredRingGrading.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (FilteredRingGrading.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (convex_measure_le_lem_4022 _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (FilteredRingGrading.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (convex_measure_le_lem_4022 _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact convex_measure_le_lem_2910 h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact convex_measure_le_lem_2910 ((convex_measure_eq_lem_5090 _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
