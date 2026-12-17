module

public import Proofs.Measure.MeasurableMeasureFilterDefs

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5321
variable {L : Type*} [aux_sym_7861 L]

theorem i_inf_eq_of_tendsto_nhds_lem (x : aux_sym_6440 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem i_sup_eq_of_tendsto_nhds_lem (x : aux_sym_6440 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem i_inf_lt_lem (x : aux_sym_6440 L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem i_inf_eq_lem_6 (x : aux_sym_6440 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem i_sup_eq_lem_13 (x : aux_sym_6440 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem aux_mem_lem_2651 {K : Sublattice L} (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (aux_sym_10934 : ∀ S ∈ K, aux_sym_6440.AuxNs6352 x x' S) (a : ℝ) :
    x.step a ∈ auxDef_142 K := by
  have dense : Dense {t | 0 < x.aux_decl_3 {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← i_inf_eq_of_tendsto_nhds_lem x (fun n => (mem n).1) lim]
  refine i_inf_mem_lem_4 closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.aux_decl_3 {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.aux_lem_330 null, fun S hS => (h.aux_iff_lem_110 S).1 (aux_sym_10934 S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : AuxNs3234 Ω L)

theorem i_inf_i_inter_eq_of_measurable_lem_2 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.i_inf_i_inter_eq_of_measurable_lem fun n => hE _, ← he.iInf_comp]

theorem eq_zero_of_measurable_lem {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.measurable_fld_7 E hE, h, aux_sym_7861.val_bot])

theorem eq_of_measurable_lem_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := eq_zero_of_measurable_lem C (hE.inter hF) (by rw [C.measurable_fld_2 E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := eq_zero_of_measurable_lem C (hE.union hF).compl (by
    have c := C.of_measurable_lem_54 (hE.union hF)
    rw [C.measurable_fld_5 E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.aux_le_lem_9417 hF hE.compl ?_).antisymm (C.aux_le_lem_9417 hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem measurable_le_lem (x : aux_sym_6440 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E aux_sym_8596 cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (aux_sym_8596 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← i_inf_lt_lem]
  simp only [← cell]
  rw [← i_inf_i_inter_eq_of_measurable_lem_2 C fun q : {q : ℚ // (q : ℝ) < a} => aux_sym_8596 q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem aux_lem_8729 (x : aux_sym_6440 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, aux_sym_8596, cell⟩ := measurable_le_lem C x hx
  have h_step_30183 : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const aux_sym_8596
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    eq_zero_of_measurable_lem C (.iInter fun n => h_step_30183 n) (by
      simp only [C.i_inf_i_inter_eq_of_measurable_lem fun n : ℕ => h_step_30183 n, cell, i_inf_eq_lem_6])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    eq_zero_of_measurable_lem C (MeasurableSet.iUnion fun n : ℕ => h_step_30183 (-n)).compl (by
      have c := C.of_measurable_lem_54 (MeasurableSet.iUnion fun n : ℕ => h_step_30183 (-n))
      simp only [C.i_sup_i_union_eq_of_measurable_lem_3 fun n : ℕ => h_step_30183 (-n), cell, i_sup_eq_lem_13] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, aux_sym_8596.ereal_toReal, fun a => ?_⟩
  have h_step_48068 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const aux_sym_8596.ereal_toReal
  rw [← cell]
  refine (C.aux_le_lem_9417 h_step_48068 (h_step_30183 a) ?_).antisymm (C.aux_le_lem_9417 (h_step_30183 a) h_step_48068 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem le_of_measurable_lem_6 {x x' : aux_sym_6440 L} (h : aux_sym_6440.aux_sym_9799 x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (aux_sym_8596 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have h_step_30183 : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const aux_sym_8596
  have compl := (h.symm.i_sup_mem_lem_5 a).symm
  rw [← i_sup_eq_of_tendsto_nhds_lem x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.i_sup_i_union_eq_of_measurable_lem_3 h_step_30183] at compl
  rw [← e, eq_of_measurable_lem_3 C (.iUnion h_step_30183) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem aux_lem_32137 {J : Type} {x x' : J → aux_sym_6440 L} (h : aux_sym_6440.AuxNs3561 x x') :
    ∃ C : AuxNs3234 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, aux_sym_6440.AuxNs6352 (x j) (x' j) S) → C.AuxNs6352 S := by
  have aux_sym_5846 := fun j => (h.aux_sym_2786 j).aux_subset_lem_98
  let K : Sublattice L :=
    { carrier := {S | ∀ j, aux_sym_6440.AuxNs6352 (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (aux_sym_5846 j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (aux_sym_5846 j).2.2.2.1 (hS j) (hT j) }
  have closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K := fun S hS j =>
    (aux_sym_5846 j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.aux_sym_10934 i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.aux_sym_10934 i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := MeasurableMeasureNs8 (K := K) (fun j => (aux_sym_5846 j).1) (fun j => (aux_sym_5846 j).2.1) closed
  have step := fun j a => cells _ (aux_mem_lem_2651 closed (h.aux_sym_2786 j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have aux_sym_10834 := fun j a =>
    cells _ (aux_mem_lem_2651 closed (h.aux_sym_2786 j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f aux_sym_8596 cell using fun j => aux_lem_8729 C (x j) (step j)
  exact ⟨C.aux_sym_254 (fun ω j => f j ω) (Measurable.of_eval aux_sym_8596),
    fun j a => ⟨cell j a, le_of_measurable_lem_6 C (h.aux_sym_2786 j) (aux_sym_10834 j) (aux_sym_8596 j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval aux_sym_8596 hE)⟩

end aux_sym_4249.AuxNs5321
