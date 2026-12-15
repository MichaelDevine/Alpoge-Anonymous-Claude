module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegral34

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_3136 (x y : FilteredRingGrading L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (core_arithmetic_prop_lem_8 x y).step (a + b) := by
  rw [core_arithmetic_eq_of_sum_lem_30]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem log_card_sum_le_lem_2 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : core_arithmetic_prop_lem_8 x y ≤ z := fun c => by
  rw [core_arithmetic_eq_of_sum_lem_30, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem convex_measure_le_lem_30 {x x' y y' : FilteredRingGrading L} (h : x ≤ x') (h' : y ≤ y') : core_arithmetic_prop_lem_8 x y ≤ core_arithmetic_prop_lem_8 x' y' :=
  log_card_sum_le_lem_2 fun a b => (inf_le_inf (h a) (h' b)).trans (convex_measure_le_lem_3136 x' y' a b)

theorem abs_eq_lem_26 (x : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 x (const c) = x.convex_measure_eq_lem_126 c := by
  refine le_antisymm (log_card_sum_le_lem_2 fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [convex_measure_le_lem_886 h, inf_bot_eq]; exact bot_le
  · have := convex_measure_le_lem_3136 x (const c) (a - c) c
    rwa [convex_measure_lt_lem_302 le_rfl, inf_top_eq, sub_add_cancel] at this

theorem convex_measure_le_lem_1718 (x y : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 (x.convex_measure_eq_lem_126 c) y ≤ (core_arithmetic_prop_lem_8 x y).convex_measure_eq_lem_126 c :=
  log_card_sum_le_lem_2 fun a b => by
    rw [convex_measure_eq_zero_lem_412, convex_measure_eq_zero_lem_412, ← sub_add_eq_add_sub]
    exact convex_measure_le_lem_3136 x y (a - c) b

theorem convex_measure_eq_lem_6144 (x y : FilteredRingGrading L) (c : ℝ) : core_arithmetic_prop_lem_8 (x.convex_measure_eq_lem_126 c) y = (core_arithmetic_prop_lem_8 x y).convex_measure_eq_lem_126 c := by
  refine le_antisymm (convex_measure_le_lem_1718 x y c) fun a => ?_
  have := convex_measure_le_lem_1718 (x.convex_measure_eq_lem_126 c) y (-c) (a - c)
  rwa [convex_measure_eq_lem_364, add_neg_cancel, convex_measure_eq_lem_2798, convex_measure_eq_zero_lem_412, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) {a : ℝ}

theorem convex_measure_le_lem_3024 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem convex_measure_le_lem_566 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (convex_measure_le_lem_3024 h x ((hc c).2 le_rfl))

theorem convex_measure_lt_lem_150 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => convex_measure_le_lem_3024 h x (ha b))

theorem convex_measure_le_lem_762 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem abs_le_lem_1344 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [abs_le_lem_2240, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | coeff_ne_zero_of_val_lem
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem convex_measure_eq_lem_92 (h : ConvexMeasureNs412 id) (x : FilteredRingGrading L) : comp id h x = x := by
  ext a; exact convex_measure_le_lem_566 h x fun _ => Iff.rfl

theorem abs_lt_lem_544 (t : ℝ≥0) (h : ConvexMeasureNs412 fun a => t * a) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [convex_measure_eq_zero_lem_1130, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [convex_measure_lt_lem_302 ha, convex_measure_lt_lem_150 h x fun b => by simpa using ha]
    · rw [convex_measure_le_lem_886 ha, convex_measure_le_lem_762 h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [convex_measure_le_lem_3558 ht, convex_measure_le_lem_566 h x fun b => (div_le_iff₀' pos).symm]

theorem convex_measure_eq_lem_6086 (A : ℝ≥0) (h : ConvexMeasureNs412 fun a => max (-A) (min A a)) (x : FilteredRingGrading L) : convex_measure_le_lem_8 A x = comp _ h x := by
  ext a
  rw [convex_measure_le_lem_2954]
  split_ifs with h₁ h₂
  · rw [convex_measure_lt_lem_150 h x fun b => h₁.trans (le_max_left _ _)]
  · rw [convex_measure_le_lem_566 h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [convex_measure_le_lem_762 h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem convex_measure_eq_lem_1216 {δ θ : ℝ} (hδ : 0 < δ) (h : ConvexMeasureNs412 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : FilteredRingGrading L) :
    convex_measure_prop_lem δ θ hδ x = comp _ h x := by
  ext a
  rw [convex_measure_eq_lem_5548, convex_measure_le_lem_566 h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem convex_measure_le_lem_3840 {x y : FilteredRingGrading L} {δ : ℝ} (h : x ≤ y.convex_measure_eq_lem_126 δ) : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      convex_measure_eq_lem_1912, tendsto_eq_lem_66, ← convex_measure_eq_zero_lem_412, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_eq_lem_210 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable one_le_two

theorem integrable_eq_lem_126 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_464 x y).integrable one_le_two

theorem integral_eq_lem_418 (x y : FilteredRingGrading L) : x.integrable_integral_eq_of_tendsto_lem = ∫ p, p.1 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integrable_integral_eq_lem_28 (x y : FilteredRingGrading L) : y.integrable_integral_eq_of_tendsto_lem = ∫ p, p.2 ∂complex_analytic_eq_lem_698 x y := by
  rw [integrable_integral_eq_of_tendsto_lem, ← convex_measure_eq_lem_2862 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem convex_measure_le_lem_930 {x y : FilteredRingGrading L} (h : x ≤ y) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y := by
  have le : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 := by
    simpa using convex_measure_le_lem_3840 (δ := 0) (by rwa [convex_measure_eq_lem_2798])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[complex_analytic_eq_lem_698 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) le]
    refine le_antisymm (integral_mono_ae (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) le) ?_
    rwa [← integral_eq_lem_418, ← integrable_integral_eq_lem_28]
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := by
    rw [← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y]
    exact Measure.map_congr eq
  ext a
  exact ConvexMeasureNs2062.convex_measure_le_lem_460 (h a) (by rw [← convex_measure_eq_lem_1800, ← convex_measure_eq_lem_1800, witt_subspace_eq_of_mvpoly_poly_lem_350])

theorem convex_measure_eq_lem_3970 (x y : FilteredRingGrading L) : (core_arithmetic_prop_lem_8 x y).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem := by
  rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_6668, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y), ← integral_eq_lem_418, ← integrable_integral_eq_lem_28]

theorem convex_measure_eq_lem_582 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map φ := by
  have m := h.mono.measurable
  rw [schemes_curves_eq_lem_2, convex_measure_eq_lem_5052, schemes_curves_eq_lem_2, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_eq_lem_70 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : Integrable φ x.schemes_curves_eq_lem_2 := by
  have := (measurable_prod_mem_lem (comp φ h x)).integrable one_le_two
  rw [convex_measure_eq_lem_582] at this
  exact this.comp_measurable h.mono.measurable

theorem card_sum_mem_lem_60 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : (comp φ h x).integrable_integral_eq_of_tendsto_lem = ∫ a, φ a ∂x.schemes_curves_eq_lem_2 := by
  rw [integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_582, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem convex_measure_eq_lem_2748 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (V x : FilteredRingGrading L) :
    core_arithmetic_prop_lem_8 (comp φ hφ V) (core_arithmetic_prop_lem_8 (comp ψ hψ V) x) = core_arithmetic_prop_lem_8 (comp (φ + ψ) h V) x := by
  refine (convex_measure_le_lem_930 (log_card_sum_le_lem_2 fun u v => abs_le_lem_1344 h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (convex_measure_le_lem_3024 hφ V le_rfl) (inf_le_inf_right _ (convex_measure_le_lem_3024  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (core_arithmetic_prop_lem_8 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (convex_measure_le_lem_3136 ..)
      _ ≤ (core_arithmetic_prop_lem_8 (comp φ hφ V) (core_arithmetic_prop_lem_8 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := convex_measure_le_lem_3136 ..
      _ ≤ (core_arithmetic_prop_lem_8 (comp φ hφ V) (core_arithmetic_prop_lem_8 (comp ψ hψ V) x)).step (u + v) :=
        FilteredRingGrading.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [convex_measure_eq_lem_3970, card_sum_mem_lem_60, Pi.add_apply]
    rw [integral_add (integrable_eq_lem_70 hφ V) (integrable_eq_lem_70 hψ V), add_assoc]

theorem convex_measure_eq_lem_412 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (x : FilteredRingGrading L) :
    core_arithmetic_prop_lem_8 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [abs_eq_lem_26, convex_measure_eq_lem_2798] using convex_measure_eq_lem_2748 φ ψ hφ hψ h x (const 0)

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
