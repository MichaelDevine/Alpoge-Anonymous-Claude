module

public import Proofs.Measure.MeasurableMeasureTendstoDefs3

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5321
variable {L : Type*} [aux_sym_7861 L]

theorem i_inf_eq_of_tendsto_nhds_lem (x : aux_sym_6440 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a)
    (lim : Tendsto u atTop (𝓝 a)) : ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun n => x.anti (lt n).le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  exact (iInf_le _ n).trans (x.anti hn.le)

theorem i_sup_eq_of_tendsto_nhds_lem (x : aux_sym_6440 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem i_inf_lt_lem (x : aux_sym_6440 L) (a : ℝ) :
    ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm ?_ (le_iInf fun q => x.anti q.2.le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (show b < a from hb)
  exact (iInf_le _ ⟨q, hqa⟩).trans (x.anti hbq.le)

theorem i_inf_eq_lem_6 (x : aux_sym_6440 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem i_sup_eq_lem_13 (x : aux_sym_6440 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

theorem aux_mem_lem_2651 {K : Sublattice L} (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {x x' : aux_sym_6440 L}
    (h : aux_sym_6440.aux_sym_9799 x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (aux_sym_10934 : ∀ S ∈ K, aux_sym_6440.AuxNs6352 x x' S) (a : ℝ) : x.step a ∈ auxDef_142 K := by
  have hA : {t : ℝ | x.aux_decl_3 {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  rw [← i_inf_eq_of_tendsto_nhds_lem x (fun n => (hu n).1) lim]
  refine i_inf_mem_lem_4 closed (fun n => ?_) fun m n hmn => x.anti (mono.monotone hmn)
  have hn : x.aux_decl_3 {u n} = 0 := not_not.1 (hu n).2
  exact ⟨x'.step (-u n), hx _, hx' _, h.aux_lem_330 hn,
    fun S hS => (h.aux_iff_lem_110 S).1 (aux_sym_10934 S hS) _ hn⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : AuxNs3234 Ω L)

theorem i_inf_i_inter_eq_of_measurable_lem_2 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.i_inf_i_inter_eq_of_measurable_lem fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem eq_zero_of_measurable_lem {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.measurable_fld_7 E hE, h, aux_sym_7861.val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem eq_of_measurable_lem_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.of_measurable_lem_54 hE
  have le : C.cell F ≤ C.cell Eᶜ := C.aux_le_lem_9417 hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact eq_zero_of_measurable_lem C (hF.inter hE) (by rw [C.measurable_fld_2 _ _ hF hE, h.symm.inf_eq_bot])
  refine AuxStruct315.aux_eq_lem_1841 le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ AuxStruct315.aux_sym_4634 (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ AuxStruct315.aux_sym_4634 (C.cell E) (C.cell Eᶜ)]

theorem measurable_le_lem (x : aux_sym_6440 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hE h_step_34580 using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have h_step_6425 : ∀ q, MeasurableSet (F q) := fun _ => .iInter fun r => hE r
  have hFc : ∀ q : ℚ, C.cell (F q) = x.step q := fun q => by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, i_inf_i_inter_eq_of_measurable_lem_2 C fun r : {r : ℚ // r ≤ q} => hE r, h_step_34580]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have h_step_10179 : ∀ a : ℝ, {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := fun a => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  refine ⟨g, .iSup fun q => .ite (h_step_6425 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
  simp only [h_step_10179 a, i_inf_i_inter_eq_of_measurable_lem_2 C fun p : {p : ℚ // (p : ℝ) < a} => h_step_6425 p, hFc,
    i_inf_lt_lem]

theorem aux_lem_8729 (x : aux_sym_6440 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hg, aux_sym_8786⟩ := measurable_le_lem C x hx
  have hm : ∀ c : ℝ, MeasurableSet {ω | (c : EReal) ≤ g ω} := fun c =>
    measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← i_inf_eq_lem_6 x]
    exact le_iInf fun n => (aux_sym_8786 n).le.trans' <|
      C.aux_le_lem_9417 hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.i_sup_i_union_eq_of_measurable_lem_3 fun n : ℕ => hm (-n)
    simp only [aux_sym_8786, i_sup_eq_lem_13] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.measurable_fld_2 _ _ hB (.iUnion fun n => hm _),
      ← C.aux_eq_lem_8136]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (eq_zero_of_measurable_lem C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (eq_zero_of_measurable_lem C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact aux_sym_8786 a ▸ (C.aux_le_lem_9417 hm' (hm a) e.le).antisymm (C.aux_le_lem_9417 (hm a) hm' e.symm.le)

theorem le_of_measurable_lem_6 {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (aux_sym_8596 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, h_step_34580⟩ := hx' a
  obtain ⟨v, -, aux_sym_6589, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' : ∀ n, MeasurableSet {ω | v n ≤ f ω} := fun n => measurableSet_le measurable_const aux_sym_8596
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (aux_sym_6589 n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.i_sup_i_union_eq_of_measurable_lem_3 hv', h_step_34580]
    simpa [cell, i_sup_eq_of_tendsto_nhds_lem x aux_sym_6589 lim] using (h.symm.i_sup_mem_lem_5 a).symm
  rw [← h_step_34580, eq_of_measurable_lem_3 C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

private def auxDef_14111 {J : Type} {x x' : J → aux_sym_6440 L} (h : aux_sym_6440.AuxNs3561 x x') : Sublattice L where
  carrier := {S | ∀ j, aux_sym_6440.AuxNs6352 (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.aux_sym_2786 j).aux_subset_lem_98.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.aux_sym_2786 j).aux_subset_lem_98.2.2.2.1 (hS j) (hT j)

theorem aux_lem_32137 {J : Type} {x x' : J → aux_sym_6440 L} (h : aux_sym_6440.AuxNs3561 x x') :
    ∃ C : AuxNs3234 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, aux_sym_6440.AuxNs6352 (x j) (x' j) S) → C.AuxNs6352 S := by
  let K := auxDef_14111 h
  have closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K := fun S hS j =>
    (h.aux_sym_2786 j).aux_subset_lem_98.2.2.2.2 fun ε hε => by
      obtain ⟨T, hT, hd⟩ := hS ε hε
      exact ⟨T, hT j, hd⟩
  obtain ⟨Ω, _, C, hcell, h_step_1592⟩ := MeasurableMeasureNs8 (K := K)
    (fun j => (h.aux_sym_2786 j).aux_subset_lem_98.1) (fun j => (h.aux_sym_2786 j).aux_subset_lem_98.2.1) closed
  have aux_sym_5024 : ∀ j a, (x j).step a ∈ auxDef_142 K := fun j =>
    aux_mem_lem_2651 closed (h.aux_sym_2786 j) (fun b i => (h.aux_sym_10934 i j).1 b) (fun b i => (h.aux_sym_10934 i j).2 b)
      fun S hS => hS j
  have h_step_8220 : ∀ j a, (x' j).step a ∈ auxDef_142 K := fun j =>
    aux_mem_lem_2651 closed (h.aux_sym_2786 j).symm (fun b i => (h.aux_sym_10934 i j).2 b)
      (fun b i => (h.aux_sym_10934 i j).1 b) fun S hS => (hS j).symm
  choose f hf hfc using fun j => aux_lem_8729 C (x j) fun a => hcell _ (aux_sym_5024 j a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.aux_sym_254 _ hπ, fun j a => ⟨hfc j a, le_of_measurable_lem_6 C (h.aux_sym_2786 j)
    (fun b => hcell _ (h_step_8220 j b)) (hf j) (hfc j) a⟩, fun S hS E hE => h_step_1592 S hS _ (hπ hE)⟩

end aux_sym_4249.AuxNs5321
