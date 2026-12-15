module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegral34Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_3136 (x y : FilteredRingGrading L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (core_arithmetic_prop_lem_8 x y).step (a + b) := by
  rw [core_arithmetic_eq_of_sum_lem_30]
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem log_card_sum_le_lem_2 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    core_arithmetic_prop_lem_8 x y ≤ z := by
  intro c
  rw [core_arithmetic_eq_of_sum_lem_30, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem convex_measure_le_lem_30 {x x' y y' : FilteredRingGrading L} (h : x ≤ x') (h' : y ≤ y') : core_arithmetic_prop_lem_8 x y ≤ core_arithmetic_prop_lem_8 x' y' :=
  log_card_sum_le_lem_2 fun a b => (inf_le_inf (h a) (h' b)).trans (convex_measure_le_lem_3136 x' y' a b)

theorem abs_eq_lem_26 (x : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 x (const c) = x.convex_measure_eq_lem_126 c := by
  refine le_antisymm (log_card_sum_le_lem_2 fun a b => ?_) fun d => ?_
  · rw [convex_measure_eq_zero_lem_412, convex_measure_le_lem_3048]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [convex_measure_eq_zero_lem_412, convex_measure_lt_lem_302] using convex_measure_le_lem_3136 x (const c) (d - c) c

theorem convex_measure_le_lem_1718 (x y : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 (x.convex_measure_eq_lem_126 c) y ≤ (core_arithmetic_prop_lem_8 x y).convex_measure_eq_lem_126 c :=
  log_card_sum_le_lem_2 fun a b => by
    rw [convex_measure_eq_zero_lem_412, convex_measure_eq_zero_lem_412]
    exact (convex_measure_le_lem_3136 x y (a - c) b).trans_eq (congrArg (core_arithmetic_prop_lem_8 x y).step (by ring))

theorem convex_measure_eq_lem_6144 (x y : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 (x.convex_measure_eq_lem_126 c) y = (core_arithmetic_prop_lem_8 x y).convex_measure_eq_lem_126 c := by
  refine le_antisymm (convex_measure_le_lem_1718 x y c) fun d => ?_
  simpa [convex_measure_eq_lem_364] using convex_measure_le_lem_1718 (x.convex_measure_eq_lem_126 c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) {a : ℝ}

theorem convex_measure_le_lem_3024 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [abs_le_lem_2240]
  exact le_iSup₂_of_le b hb le_rfl

theorem convex_measure_le_lem_566 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [abs_le_lem_2240, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem convex_measure_lt_lem_150 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [abs_le_lem_2240, ha, x.top]

theorem convex_measure_le_lem_762 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [abs_le_lem_2240, fun b => not_le.2 (ha b)]

theorem abs_le_lem_1344 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [abs_le_lem_2240, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem convex_measure_le_lem_4256 {φ ψ χ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (hχ : ConvexMeasureNs412 χ) (x : FilteredRingGrading L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  abs_le_lem_1344 hφ x fun s hs => by
    rw [inf_comm]
    refine abs_le_lem_1344 hψ x fun t ht => ?_
    refine le_trans ?_ (convex_measure_le_lem_3024 hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem convex_measure_eq_lem_92 (h : ConvexMeasureNs412 id) (x : FilteredRingGrading L) : comp id h x = x :=
  FilteredRingGrading.ext (funext fun a => convex_measure_le_lem_566 h x (c := a) fun _ => Iff.rfl)

theorem abs_lt_lem_544 (t : ℝ≥0) (h : ConvexMeasureNs412 fun a => t * a) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 t x = comp _ h x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [convex_measure_eq_zero_lem_1130, convex_measure_le_lem_3048]
  split_ifs with ht ha
  · exact (convex_measure_lt_lem_150 h x fun b => by simpa [ht] using ha).symm
  · exact (convex_measure_le_lem_762 h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (convex_measure_le_lem_566 h x fun b => (div_le_iff₀' ht').symm).symm

theorem convex_measure_eq_lem_6086 (A : ℝ≥0) (h : ConvexMeasureNs412 fun a => max (-A) (min A a)) (x : FilteredRingGrading L) :
    convex_measure_le_lem_8 A x = comp _ h x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_le_lem_2954]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (convex_measure_lt_lem_150 h x fun b => le_max_of_le_left h1).symm
  · refine (convex_measure_le_lem_566 h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (convex_measure_le_lem_762 h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem convex_measure_eq_lem_1216 {δ θ : ℝ} (hδ : 0 < δ) (h : ConvexMeasureNs412 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : FilteredRingGrading L) :
    convex_measure_prop_lem δ θ hδ x = comp _ h x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_5548]
  refine (convex_measure_le_lem_566 h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem convex_measure_le_lem_3840 {x y : FilteredRingGrading L} {δ : ℝ} (h : x ≤ y.convex_measure_eq_lem_126 δ) :
    ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, complex_analytic_eq_lem_698 x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_1912, tendsto_eq_lem_66,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, norm_le_lem_540.le, mem_Iio.2 (by linarith)⟩

theorem integrable_eq_lem_210 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable one_le_two

theorem integrable_eq_lem_126 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_464 x y).integrable one_le_two

theorem integral_eq_lem_418 (x y : FilteredRingGrading L) : x.integrable_integral_eq_of_tendsto_lem = ∫ p, p.1 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integrable_integral_eq_lem_28 (x y : FilteredRingGrading L) : y.integrable_integral_eq_of_tendsto_lem = ∫ p, p.2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_2862 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem convex_measure_le_lem_930 {x y : FilteredRingGrading L} (h : x ≤ y) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y := by
  have hle : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 := by
    simpa using convex_measure_le_lem_3840 (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) hle).1
    (le_antisymm (integral_mono_ae (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) hle)
      (by rwa [← integral_eq_lem_418, ← integrable_integral_eq_lem_28]))
  refine FilteredRingGrading.ext (funext fun a => ConvexMeasureNs2062.convex_measure_le_lem_460 (h a) ?_)
  rw [← measurable_eq_lem_130 x y a, ← convex_measure_eq_lem_1912 x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem convex_measure_eq_lem_3970 (x y : FilteredRingGrading L) : (core_arithmetic_prop_lem_8 x y).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem := by
  rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_6668, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y), ← integral_eq_lem_418, ← integrable_integral_eq_lem_28]

theorem convex_measure_eq_lem_582 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [schemes_curves_eq_lem_2, convex_measure_eq_lem_5052 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), schemes_curves_eq_lem_2,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrable_eq_lem_70 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : Integrable φ x.schemes_curves_eq_lem_2 := by
  obtain ⟨C, hC⟩ := h.abelian_heights_le_lem_190
  refine Integrable.mono'
    (((integrable_const 1).add ((measurable_prod_mem_lem x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem card_sum_mem_lem_60 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).integrable_integral_eq_of_tendsto_lem = ∫ a, φ a ∂x.schemes_curves_eq_lem_2 := by
  rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_582, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem convex_measure_eq_lem_7338 {φ ψ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ))
    (x : FilteredRingGrading L) : (comp (φ + ψ) h x).integrable_integral_eq_of_tendsto_lem = (comp φ hφ x).integrable_integral_eq_of_tendsto_lem + (comp ψ hψ x).integrable_integral_eq_of_tendsto_lem := by
  rw [card_sum_mem_lem_60, card_sum_mem_lem_60, card_sum_mem_lem_60]
  exact integral_add (integrable_eq_lem_70 hφ x) (integrable_eq_lem_70 hψ x)

theorem convex_measure_eq_lem_2748 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (V x : FilteredRingGrading L) :
    core_arithmetic_prop_lem_8 (comp φ hφ V) (core_arithmetic_prop_lem_8 (comp ψ hψ V) x) = core_arithmetic_prop_lem_8 (comp (φ + ψ) h V) x := by
  refine (convex_measure_le_lem_930 (log_card_sum_le_lem_2 fun a b => abs_le_lem_1344 h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((convex_measure_le_lem_3136 _ _ (φ s) (ψ s + b)).trans ((core_arithmetic_prop_lem_8 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (convex_measure_le_lem_3024 hφ V le_rfl))
      ((inf_le_inf_right _ (convex_measure_le_lem_3024 hψ V le_rfl)).trans (convex_measure_le_lem_3136 _ x (ψ s) b))
  · rw [convex_measure_eq_lem_3970, convex_measure_eq_lem_3970, convex_measure_eq_lem_3970, convex_measure_eq_lem_7338 hφ hψ, add_assoc]

theorem convex_measure_eq_lem_412 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (x : FilteredRingGrading L) :
    core_arithmetic_prop_lem_8 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine convex_measure_le_lem_930 (log_card_sum_le_lem_2 fun a b => convex_measure_le_lem_4256 hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [convex_measure_eq_lem_3970, convex_measure_eq_lem_7338 hφ hψ]

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
