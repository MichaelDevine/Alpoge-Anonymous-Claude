module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322LimitsConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_mem_of_measurable_lem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : FilteredRingGrading L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [CoreArithmeticExtendNs4.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 anti.directed_le]
  exact convex_measure_eq_of_mono_lem_32 (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem convex_measure_mem_lem_196 {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem convex_measure_mem_lem_492 (x y : FilteredRingGrading L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (complex_analytic_eq_lem_698 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (complex_analytic_eq_lem_698 x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← convex_measure_mem_of_measurable_lem (μ := complex_analytic_eq_lem_698 x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [tendsto_eq_lem_66, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, convex_measure_mem_lem_196 hU]
  rw [← convex_measure_mem_of_measurable_lem y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, convex_measure_mem_lem_196 hV]

theorem convex_measure_eq_lem_5052 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (comp φ hφ x) (comp ψ hψ y) = (complex_analytic_eq_lem_698 x y).map fun p => (φ p.1, ψ p.2) :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    have measurable_exp_eq_of_cont_lem_2 : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply measurable_exp_eq_of_cont_lem_2 (measurableSet_Ici.prod measurableSet_Ici), abs_le_lem_2240, abs_le_lem_2240,
      ← convex_measure_mem_lem_492 x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem convex_measure_mem_lem_276 (x : FilteredRingGrading L) : complex_analytic_eq_lem_698 x x = x.schemes_curves_eq_lem_2.map fun a => (a, a) :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← convex_measure_eq_lem_1800,
      ← Ici_inter_Ici]
    rfl

theorem convex_measure_mem_lem_166 (x : FilteredRingGrading L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) : ConvexMeasureNs412 fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  abelian_heights_le_lem_190 := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem abs_lt_lem_544 (t : ℝ≥0) (x : FilteredRingGrading L) : tensorLiouvilleDef_6 t x = comp _ (convex_measure_eq_lem_5734 t) x := by
  ext a
  rw [abs_le_lem_2240]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [convex_measure_eq_zero_lem_1130, ite_eq_left rfl, convex_measure_le_lem_3048]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [convex_measure_le_lem_3558 ht, ← convex_measure_mem_lem_166]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem convex_measure_eq_lem_6924 (s t : ℝ≥0) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t y) = (complex_analytic_eq_lem_698 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [abs_lt_lem_544, abs_lt_lem_544, convex_measure_eq_lem_5052]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem convex_measure_eq_lem_92 (x : FilteredRingGrading L) : comp id convex_measure_eq_lem_3378 x = x := FilteredRingGrading.ext (funext fun a => convex_measure_mem_lem_166 x a)

theorem convex_measure_prop_lem_1618 {U : Set ℝ} (hU : IsUpperSet U) : ConvexMeasureNs412 (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  abelian_heights_le_lem_190 := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem convex_measure_mem_lem_60 (x : FilteredRingGrading L) {U : Set ℝ} (hU : IsUpperSet U) :
    propIndicator (⨆ b ∈ U, x.step b) = comp _ (convex_measure_prop_lem_1618 hU) x := by
  ext a
  rw [abs_le_lem_2240]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [convex_measure_le_lem_3596 _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [convex_measure_lt_lem_182 _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [convex_measure_eq_lem_5914 _ h₁, none]

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
