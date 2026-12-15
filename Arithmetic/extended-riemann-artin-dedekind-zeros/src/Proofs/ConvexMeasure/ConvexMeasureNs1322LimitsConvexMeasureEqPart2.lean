module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem convex_measure_eq_of_mono_lem_32 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 hu)

theorem convex_measure_eq_of_measurable_lem_174 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (CoreArithmeticExtendNs4.tendsto_eq_lem_404 hu)
end Limits

def convexMeasureDef_116 (x y : FilteredRingGrading L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : FilteredRingGrading L)

theorem convex_measure_eq_lem_5592 : Antitone (convexMeasureDef_116 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem convex_measure_eq_lem_2428 (p : ℝ × ℝ) : (complex_analytic_eq_lem_698 x y).real (Ici p) = val (convexMeasureDef_116 x y p) :=
  Ici_prod_eq p ▸ tendsto_eq_lem_66 x y p.1 p.2

theorem convex_measure_eq_lem_630 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    convexMeasureDef_116 x y p ⊓ s.sup (fun i => convexMeasureDef_116 x y (f i)) = s.sup fun i => convexMeasureDef_116 x y (p ⊔ f i) := by
  classical
  simpa [convexMeasureDef_116, Finset.sup_image, Function.comp_def] using convex_measure_eq_lem_4058 x.anti y.anti {p} (s.image f)

theorem convex_measure_mem_lem_344 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => convexMeasureDef_116 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CoreArithmeticExtendNs4.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (convexMeasureDef_116 x y (f j)) (s.sup fun i => convexMeasureDef_116 x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, convex_measure_eq_lem_2428] at e1
    rw [convex_measure_eq_lem_630] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem convex_measure_eq_lem_168 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real (⋃ i, Ici (f i)) = val (⨆ i, convexMeasureDef_116 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact convex_measure_eq_of_mono_lem_32
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [convex_measure_mem_lem_344, Finset.sup_eq_iSup]

theorem convex_measure_eq_lem_6220 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (complex_analytic_eq_lem_698 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, convexMeasureDef_116 x y (f i)) ⊓ ⨆ k, convexMeasureDef_116 x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have matrix_linear_eq_lem_9940 := convex_measure_eq_lem_168 x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at matrix_linear_eq_lem_9940
  rw [convex_measure_eq_lem_168 x y f, convex_measure_eq_lem_168 x y g] at e1
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (⨆ i, convexMeasureDef_116 x y (f i)) (⨆ k, convexMeasureDef_116 x y (g k))]

theorem mono_eq_lem_40 (a : ℝ) : ⨆ n : ℕ, convexMeasureDef_116 x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem abs_le_lem_808 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def WittSubspaceWeightNs2 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (WittSubspaceWeightNs2 c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def WittSubspaceWeightNs2.IsConvexMeasureExistsPred2 {c : ℝ} (q : WittSubspaceWeightNs2 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem convex_measure_le_lem_4236 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : WittSubspaceWeightNs2 c, q.IsConvexMeasureExistsPred2 ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem abs_lt_lem_532 (c : ℝ) : ⋃ q : WittSubspaceWeightNs2 c, Ici q.IsConvexMeasureExistsPred2 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.IsConvexMeasureExistsPred2.1 + q.IsConvexMeasureExistsPred2.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    convex_measure_le_lem_4236⟩

def det_eq_lem_278 (c : ℝ) : L := ⨆ q : WittSubspaceWeightNs2 c, convexMeasureDef_116 x y q.IsConvexMeasureExistsPred2

theorem convex_measure_le_lem_1400 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : convexMeasureDef_116 x y p ≤ det_eq_lem_278 x y c := by
  obtain ⟨q, hq⟩ := convex_measure_le_lem_4236 h
  exact (convex_measure_eq_lem_5592 x y hq).trans (le_iSup (fun q : WittSubspaceWeightNs2 c => convexMeasureDef_116 x y q.IsConvexMeasureExistsPred2) q)

theorem abs_le_lem_864 : Antitone (det_eq_lem_278 x y) := fun _ _ h =>
  iSup_le fun q => convex_measure_le_lem_1400 x y (h.trans_lt (show _ < q.IsConvexMeasureExistsPred2.1 + q.IsConvexMeasureExistsPred2.2 from q.2))

theorem abs_le_lem_2060 (a c : ℝ) :
    (complex_analytic_eq_lem_698 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ det_eq_lem_278 x y c) := by
  simpa only [abs_le_lem_808, abs_lt_lem_532, mono_eq_lem_40, det_eq_lem_278] using
    convex_measure_eq_lem_6220 x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : WittSubspaceWeightNs2 c => q.IsConvexMeasureExistsPred2)

theorem convex_measure_eq_lem_7300 (c : ℝ) : (core_arithmetic_prop_lem_8 x y).step c = ⨅ c' : Iio c, det_eq_lem_278 x y c' := by
  rw [core_arithmetic_eq_of_sum_lem_30]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => convex_measure_le_lem_1400 x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.IsConvexMeasureExistsPred2.1, c' - q.IsConvexMeasureExistsPred2.1) : ℝ × ℝ) ≤ q.IsConvexMeasureExistsPred2 :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.IsConvexMeasureExistsPred2.1 + q.IsConvexMeasureExistsPred2.2 from q.2).le⟩
    exact (convex_measure_eq_lem_5592 x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.IsConvexMeasureExistsPred2.1)

theorem convex_measure_eq_lem_6124 : complex_analytic_eq_lem_698 x (core_arithmetic_prop_lem_8 x y) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1, p.1 + p.2) := by
  refine convex_measure_eq_lem_4326 x (core_arithmetic_prop_lem_8 x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, convex_measure_eq_of_measurable_lem_174 (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ det_eq_lem_278 x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (abs_le_lem_864 x y (hd.monotone h)))
    (fun n => abs_le_lem_2060 x y a (d n)), ← inf_iInf, convex_measure_eq_lem_7300]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (abs_le_lem_864 x y hn.le)

theorem convex_measure_eq_lem_6668 : (core_arithmetic_prop_lem_8 x y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [← convex_measure_eq_lem_2862 x (core_arithmetic_prop_lem_8 x y), convex_measure_eq_lem_6124, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
