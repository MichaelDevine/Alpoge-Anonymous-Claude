module

public import Proofs.Measure.MeasurableMeasureIntegrableLe14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem i_sup_i_union_eq_lem_2 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (aux_sym_7861.tendsto_nhds_lem_146 hu)

theorem i_inf_i_inter_eq_of_measurable_lem_3 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (aux_sym_7861.tendsto_nhds_lem_204 hu)
end Limits

def aux_sym_1413 (x y : aux_sym_6440 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : aux_sym_6440 L)

theorem aux_lem_24647 : Antitone (aux_sym_1413 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem aux_eq_lem_5321 (p : ℝ × ℝ) : (aux_decl_825 x y).real (Ici p) = val (aux_sym_1413 x y p) := by
  rw [aux_sym_1413, ← aux_eq_lem_1601, Ici_prod_Ici]

theorem eq_of_finset_lem_39 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    aux_sym_1413 x y p ⊓ s.sup (fun i => aux_sym_1413 x y (f i)) = s.sup fun i => aux_sym_1413 x y (p ⊔ f i) := by
  classical
  have h := of_finset_lem_206 x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem i_union_eq_of_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (aux_decl_825 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => aux_sym_1413 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [aux_sym_7861.val_bot]
  | insert j s _ ih =>
    have aux_sym_8596 := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have aux_sym_4634 := AuxStruct315.aux_sym_4634 (aux_sym_1413 x y (f j)) (s.sup fun i => aux_sym_1413 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at aux_sym_8596
    rw [eq_of_finset_lem_39] at aux_sym_4634
    rw [ih, ih, aux_eq_lem_5321] at aux_sym_8596
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem i_sup_i_union_eq_lem {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (aux_decl_825 x y).real (⋃ i, Ici (f i)) = val (⨆ i, aux_sym_1413 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine i_sup_i_union_eq_lem_2 (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [i_union_eq_of_finset_lem_5, Finset.sup_eq_iSup]

theorem i_sup_i_union_lem {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (aux_decl_825 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, aux_sym_1413 x y (f i)) ⊓ ⨆ k, aux_sym_1413 x y (g k)) := by
  have aux_sym_8596 := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have aux_sym_4634 := AuxStruct315.aux_sym_4634 (⨆ i, aux_sym_1413 x y (f i)) (⨆ k, aux_sym_1413 x y (g k))
  have both := i_sup_i_union_eq_lem x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, i_sup_i_union_eq_lem, i_sup_i_union_eq_lem] at aux_sym_8596
  linarith

theorem i_sup_eq_lem_28 (a : ℝ) : ⨆ n : ℕ, aux_sym_1413 x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [aux_sym_1413]
  rw [← aux_sym_7861.i_sup_eq_lem_11 mono.directed_le, top, inf_top_eq]

theorem i_union_le_lem_3 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def AuxNs4698 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (AuxNs4698 c) := Subtype.countable

def AuxNs4698.aux_sym_283 {c : ℝ} (q : AuxNs4698 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem aux_lem_32368 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : AuxNs4698 c, q.aux_sym_283 ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem i_union_lt_lem (c : ℝ) : ⋃ q : AuxNs4698 c, Ici q.aux_sym_283 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), aux_lem_32368⟩

def aux_sym_8482 (c : ℝ) : L := ⨆ q : AuxNs4698 c, aux_sym_1413 x y q.aux_sym_283

theorem aux_le_lem_3469 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : aux_sym_1413 x y p ≤ aux_sym_8482 x y c :=
  (aux_lem_32368 h).elim fun q hq => le_iSup_of_le q (aux_lem_24647 x y hq)

theorem aux_lem_12233 : Antitone (aux_sym_8482 x y) := fun _ _ h => iSup_le fun q => aux_le_lem_3469 x y (h.trans_lt q.2)

theorem aux_le_lem_8839 (a c : ℝ) :
    (aux_decl_825 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ aux_sym_8482 x y c) := by
  rw [← i_union_le_lem_3, ← i_union_lt_lem, i_sup_i_union_lem, i_sup_eq_lem_28, aux_sym_8482]

theorem i_inf_eq_lem_25 (c : ℝ) : (aux_sym_39 x y).step c = ⨅ c' : Iio c, aux_sym_8482 x y c' := by
  rw [aux_eq_lem_6176, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => aux_le_lem_3469 x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.aux_sym_283.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem aux_lem_26793 : aux_decl_825 x (aux_sym_39 x y) = (aux_decl_825 x y).map fun p => (p.1, p.1 + p.2) :=
  eq_of_measure_lem_10 _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), i_inf_eq_lem_25, inf_iInf,
      ← i_inf_i_inter_eq_of_measurable_lem_3 (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (aux_lem_12233 x y (Subtype.coe_le_coe.2 l))) fun c' => aux_le_lem_8839 x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem aux_lem_28969 : (aux_sym_39 x y).aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [← aux_eq_lem_6242 x (aux_sym_39 x y), aux_lem_26793, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end aux_sym_4249.aux_sym_6440.AuxNs4192
