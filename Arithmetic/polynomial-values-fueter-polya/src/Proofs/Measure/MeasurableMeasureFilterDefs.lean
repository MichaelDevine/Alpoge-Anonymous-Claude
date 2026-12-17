module

public import Proofs.Measure.MeasurableMeasureIdeal

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs5321
variable {L : Type*} [aux_sym_7861 L] {K : Sublattice L}

structure AuxNs37 (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem aux_iff_lem_1312 {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := AuxStruct315.aux_sym_4634 (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, aux_sym_7861.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (AuxStruct315.aux_eq_lem_1841 (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace AuxNs37
variable {e e' f f' : L}

theorem symm (h : AuxNs37 K e e') : AuxNs37 K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : AuxNs37 K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem aux_le_lem_7 (h : AuxNs37 K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem aux_eq_lem_4526 (h : AuxNs37 K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine AuxStruct315.aux_eq_lem_1841 (h.aux_le_lem_7 hf c.disjoint.symm) ?_
  have h₁ := AuxStruct315.aux_sym_4634 e f
  have h₂ := AuxStruct315.aux_sym_4634 e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem aux_sym_19 (h : AuxNs37 K e e') (g : AuxNs37 K f f') (le : e ≤ f) : f' ≤ e' :=
  h.aux_le_lem_7 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem aux_eq_lem_165 (h : AuxNs37 K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem aux_decl_208 (h : AuxNs37 K e e') (g : AuxNs37 K f f') : AuxNs37 K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.aux_eq_lem_165 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem aux_decl_213 (h : AuxNs37 K e e') (g : AuxNs37 K f f') : AuxNs37 K (e ⊔ f) (e' ⊓ f') := (h.symm.aux_decl_208 g.symm).symm

theorem i_inf_i_sup_lem (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, AuxNs37 K (e n) (e' n))
    (mono : Monotone e) : AuxNs37 K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).aux_sym_19 (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, aux_sym_7861.i_sup_eq_lem_11 mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [aux_sym_7861.i_inf_eq_lem_11 anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (aux_iff_lem_1312 compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((aux_sym_7861.tendsto_nhds_lem_146 mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((aux_sym_7861.tendsto_nhds_lem_204 anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [AuxStruct315.aux_eq_lem_3923 (iInf_le e' n)]; linarith⟩
  · have up := aux_sym_7861.tendsto_nhds_lem_146 (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := aux_sym_7861.tendsto_nhds_lem_204 (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [aux_sym_7861.i_sup_eq_lem_11 mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (aux_iff_lem_1312 (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end AuxNs37

def auxDef_142 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', AuxNs37 K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.aux_decl_213 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.aux_decl_208 g⟩

theorem i_inf_mem_lem_4 (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ auxDef_142 K)
    (anti : Antitone e) : ⨅ n, e n ∈ auxDef_142 K := by
  choose e' he using h
  exact ⟨_, (AuxNs37.i_inf_i_sup_lem closed (fun n => (he n).symm) fun m n l => (he n).aux_sym_19 (he m) (anti l)).symm⟩

theorem MeasurableMeasureNs8.{u} {L : Type u} [aux_sym_7861 L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : AuxNs3234 Ω L),
      (∀ e ∈ auxDef_142 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.AuxNs6352 S := by
  let _ : BoundedOrder (auxDef_142 K) := Subtype.boundedOrder ⟨_, (AuxNs37.top hb ht).symm⟩ ⟨_, AuxNs37.top hb ht⟩
  let _ : DistribLattice (auxDef_142 K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.aux_eq_lem_165 hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (auxDef_142 K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (auxDef_142 K)
  let ι : BoundedLatticeHom (auxDef_142 K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := eq_of_i_sup_lem_5 (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, AuxNs37.i_inf_i_sup_lem closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurable_lem_91 (⟨e, he⟩ : auxDef_142 K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.of_measurable_lem_54 hE
  rw [h₁, h₂] at compl ⊢
  exact he.aux_eq_lem_4526 hf.mem compl ▸ he.cut S hS

end aux_sym_4249.AuxNs5321
