module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem convex_measure_eq_of_mono_lem_32 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 hu)

theorem convex_measure_eq_of_measurable_lem_174 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CoreArithmeticExtendNs4.tendsto_eq_lem_404 hu)
end Limits

def convexMeasureDef_116 (x y : FilteredRingGrading L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : FilteredRingGrading L)

theorem convex_measure_eq_lem_5592 : Antitone (convexMeasureDef_116 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem convex_measure_eq_lem_2428 (p : ℝ × ℝ) : (complex_analytic_eq_lem_698 x y).real (Ici p) = val (convexMeasureDef_116 x y p) := by
  rw [convexMeasureDef_116, ← tendsto_eq_lem_66, Ici_prod_Ici]

theorem convex_measure_eq_lem_630 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    convexMeasureDef_116 x y p ⊓ s.sup (fun i => convexMeasureDef_116 x y (f i)) = s.sup fun i => convexMeasureDef_116 x y (p ⊔ f i) := by
  classical
  have h := convex_measure_eq_lem_4058 x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem convex_measure_mem_lem_344 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => convexMeasureDef_116 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CoreArithmeticExtendNs4.val_bot]
  | insert j s _ ih =>
    have measurable_exp_eq_of_cont_lem_2 := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have matrix_linear_exists_of_matrix_lem_30 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (convexMeasureDef_116 x y (f j)) (s.sup fun i => convexMeasureDef_116 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at measurable_exp_eq_of_cont_lem_2
    rw [convex_measure_eq_lem_630] at matrix_linear_exists_of_matrix_lem_30
    rw [ih, ih, convex_measure_eq_lem_2428] at measurable_exp_eq_of_cont_lem_2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem convex_measure_eq_lem_168 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real (⋃ i, Ici (f i)) = val (⨆ i, convexMeasureDef_116 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine convex_measure_eq_of_mono_lem_32 (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [convex_measure_mem_lem_344, Finset.sup_eq_iSup]

theorem convex_measure_eq_lem_6220 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, convexMeasureDef_116 x y (f i)) ⊓ ⨆ k, convexMeasureDef_116 x y (g k)) := by
  have measurable_exp_eq_of_cont_lem_2 := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have matrix_linear_exists_of_matrix_lem_30 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (⨆ i, convexMeasureDef_116 x y (f i)) (⨆ k, convexMeasureDef_116 x y (g k))
  have both := convex_measure_eq_lem_168 x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, convex_measure_eq_lem_168, convex_measure_eq_lem_168] at measurable_exp_eq_of_cont_lem_2
  linarith

theorem mono_eq_lem_40 (a : ℝ) : ⨆ n : ℕ, convexMeasureDef_116 x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [convexMeasureDef_116]
  rw [← CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le, top, inf_top_eq]

theorem abs_le_lem_808 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def WittSubspaceWeightNs2 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (WittSubspaceWeightNs2 c) := Subtype.countable

def WittSubspaceWeightNs2.IsConvexMeasureExistsPred2 {c : ℝ} (q : WittSubspaceWeightNs2 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem convex_measure_le_lem_4236 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : WittSubspaceWeightNs2 c, q.IsConvexMeasureExistsPred2 ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem abs_lt_lem_532 (c : ℝ) : ⋃ q : WittSubspaceWeightNs2 c, Ici q.IsConvexMeasureExistsPred2 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), convex_measure_le_lem_4236⟩

def det_eq_lem_278 (c : ℝ) : L := ⨆ q : WittSubspaceWeightNs2 c, convexMeasureDef_116 x y q.IsConvexMeasureExistsPred2

theorem convex_measure_le_lem_1400 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : convexMeasureDef_116 x y p ≤ det_eq_lem_278 x y c :=
  (convex_measure_le_lem_4236 h).elim fun q hq => le_iSup_of_le q (convex_measure_eq_lem_5592 x y hq)

theorem abs_le_lem_864 : Antitone (det_eq_lem_278 x y) := fun _ _ h => iSup_le fun q => convex_measure_le_lem_1400 x y (h.trans_lt q.2)

theorem abs_le_lem_2060 (a c : ℝ) :
    (complex_analytic_eq_lem_698 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ det_eq_lem_278 x y c) := by
  rw [← abs_le_lem_808, ← abs_lt_lem_532, convex_measure_eq_lem_6220, mono_eq_lem_40, det_eq_lem_278]

theorem convex_measure_eq_lem_7300 (c : ℝ) : (core_arithmetic_prop_lem_8 x y).step c = ⨅ c' : Iio c, det_eq_lem_278 x y c' := by
  rw [core_arithmetic_eq_of_sum_lem_30, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => convex_measure_le_lem_1400 x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.IsConvexMeasureExistsPred2.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem convex_measure_eq_lem_6124 : complex_analytic_eq_lem_698 x (core_arithmetic_prop_lem_8 x y) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1, p.1 + p.2) :=
  convex_measure_eq_lem_4326 _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_7300, inf_iInf,
      ← convex_measure_eq_of_measurable_lem_174 (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (abs_le_lem_864 x y (Subtype.coe_le_coe.2 l))) fun c' => abs_le_lem_2060 x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem convex_measure_eq_lem_6668 : (core_arithmetic_prop_lem_8 x y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [← convex_measure_eq_lem_2862 x (core_arithmetic_prop_lem_8 x y), convex_measure_eq_lem_6124, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
