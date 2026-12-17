module

public import Proofs.Measure.MeasurableMeasureIntegrableLe66

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem i_sup_i_union_eq_lem_2 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (aux_sym_7861.tendsto_nhds_lem_146 hu)

theorem i_inf_i_inter_eq_of_measurable_lem_3 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (aux_sym_7861.tendsto_nhds_lem_204 hu)
end Limits

def aux_sym_1413 (x y : aux_sym_6440 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : aux_sym_6440 L)

theorem aux_lem_24647 : Antitone (aux_sym_1413 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem aux_eq_lem_5321 (p : ℝ × ℝ) : (aux_decl_825 x y).real (Ici p) = val (aux_sym_1413 x y p) :=
  Ici_prod_eq p ▸ aux_eq_lem_1601 x y p.1 p.2

theorem eq_of_finset_lem_39 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    aux_sym_1413 x y p ⊓ s.sup (fun i => aux_sym_1413 x y (f i)) = s.sup fun i => aux_sym_1413 x y (p ⊔ f i) := by
  classical
  simpa [aux_sym_1413, Finset.sup_image, Function.comp_def] using of_finset_lem_206 x.anti y.anti {p} (s.image f)

theorem i_union_eq_of_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (aux_decl_825 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => aux_sym_1413 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [aux_sym_7861.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := AuxStruct315.aux_sym_4634 (aux_sym_1413 x y (f j)) (s.sup fun i => aux_sym_1413 x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, aux_eq_lem_5321] at e1
    rw [eq_of_finset_lem_39] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem i_sup_i_union_eq_lem {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (aux_decl_825 x y).real (⋃ i, Ici (f i)) = val (⨆ i, aux_sym_1413 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact i_sup_i_union_eq_lem_2
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [i_union_eq_of_finset_lem_5, Finset.sup_eq_iSup]

theorem i_sup_i_union_lem {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (aux_decl_825 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, aux_sym_1413 x y (f i)) ⊓ ⨆ k, aux_sym_1413 x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have aux_sym_7858 := i_sup_i_union_eq_lem x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at aux_sym_7858
  rw [i_sup_i_union_eq_lem x y f, i_sup_i_union_eq_lem x y g] at e1
  linarith [AuxStruct315.aux_sym_4634 (⨆ i, aux_sym_1413 x y (f i)) (⨆ k, aux_sym_1413 x y (g k))]

theorem i_sup_eq_lem_28 (a : ℝ) : ⨆ n : ℕ, aux_sym_1413 x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (aux_sym_7861.i_sup_eq_lem_11 hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem i_union_le_lem_3 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def AuxNs4698 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (AuxNs4698 c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def AuxNs4698.aux_sym_283 {c : ℝ} (q : AuxNs4698 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem aux_lem_32368 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : AuxNs4698 c, q.aux_sym_283 ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem i_union_lt_lem (c : ℝ) : ⋃ q : AuxNs4698 c, Ici q.aux_sym_283 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.aux_sym_283.1 + q.aux_sym_283.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    aux_lem_32368⟩

def aux_sym_8482 (c : ℝ) : L := ⨆ q : AuxNs4698 c, aux_sym_1413 x y q.aux_sym_283

theorem aux_le_lem_3469 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : aux_sym_1413 x y p ≤ aux_sym_8482 x y c := by
  obtain ⟨q, hq⟩ := aux_lem_32368 h
  exact (aux_lem_24647 x y hq).trans (le_iSup (fun q : AuxNs4698 c => aux_sym_1413 x y q.aux_sym_283) q)

theorem aux_lem_12233 : Antitone (aux_sym_8482 x y) := fun _ _ h =>
  iSup_le fun q => aux_le_lem_3469 x y (h.trans_lt (show _ < q.aux_sym_283.1 + q.aux_sym_283.2 from q.2))

theorem aux_le_lem_8839 (a c : ℝ) :
    (aux_decl_825 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ aux_sym_8482 x y c) := by
  simpa only [i_union_le_lem_3, i_union_lt_lem, i_sup_eq_lem_28, aux_sym_8482] using
    i_sup_i_union_lem x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : AuxNs4698 c => q.aux_sym_283)

theorem i_inf_eq_lem_25 (c : ℝ) : (aux_sym_39 x y).step c = ⨅ c' : Iio c, aux_sym_8482 x y c' := by
  rw [aux_eq_lem_6176]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => aux_le_lem_3469 x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.aux_sym_283.1, c' - q.aux_sym_283.1) : ℝ × ℝ) ≤ q.aux_sym_283 :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.aux_sym_283.1 + q.aux_sym_283.2 from q.2).le⟩
    exact (aux_lem_24647 x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.aux_sym_283.1)

theorem aux_lem_26793 : aux_decl_825 x (aux_sym_39 x y) = (aux_decl_825 x y).map fun p => (p.1, p.1 + p.2) := by
  refine eq_of_measure_lem_10 x (aux_sym_39 x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, i_inf_i_inter_eq_of_measurable_lem_3 (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ aux_sym_8482 x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (aux_lem_12233 x y (hd.monotone h)))
    (fun n => aux_le_lem_8839 x y a (d n)), ← inf_iInf, i_inf_eq_lem_25]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (aux_lem_12233 x y hn.le)

theorem aux_lem_28969 : (aux_sym_39 x y).aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [← aux_eq_lem_6242 x (aux_sym_39 x y), aux_lem_26793, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end aux_sym_4249.aux_sym_6440.AuxNs4192
