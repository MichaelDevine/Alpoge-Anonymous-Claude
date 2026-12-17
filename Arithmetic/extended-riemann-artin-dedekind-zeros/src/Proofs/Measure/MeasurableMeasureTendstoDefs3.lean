module

public import Proofs.Measure.MeasurableMeasureIdeal2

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

private theorem aux_eq_lem_15248 {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := AuxStruct315.aux_sym_4634 a b
  rwa [h.eq_bot, aux_sym_7861.val_bot, add_zero] at this

private theorem mem_of_tendsto_nhds_lem (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, AuxStruct315.aux_decl_247 b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem aux_iff_lem_1312 {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← aux_eq_lem_15248 (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (AuxStruct315.aux_eq_lem_1841 (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace AuxNs37
variable {e e' f f' : L}

theorem symm (h : AuxNs37 K e e') : AuxNs37 K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : AuxNs37 K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem aux_le_lem_7 (h : AuxNs37 K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem aux_eq_lem_4526 (h : AuxNs37 K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine AuxStruct315.aux_eq_lem_1841 (h.aux_le_lem_7 hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [aux_eq_lem_15248 c.disjoint, aux_eq_lem_15248 h.isCompl.disjoint] at this
  linarith

theorem aux_sym_19 (h : AuxNs37 K e e') (g : AuxNs37 K f f') (le : e ≤ f) : f' ≤ e' :=
  h.aux_le_lem_7 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem aux_eq_lem_165 (h : AuxNs37 K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem aux_decl_208 (h : AuxNs37 K e e') (g : AuxNs37 K f f') : AuxNs37 K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.aux_eq_lem_165 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem aux_decl_213 (h : AuxNs37 K e e') (g : AuxNs37 K f f') : AuxNs37 K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.aux_decl_208 g.symm).symm

theorem i_inf_i_sup_lem (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, AuxNs37 K (e n) (e' n))
    (mono : Monotone e) : AuxNs37 K (⨆ n, e n) (⨅ n, e' n) := by
  have aux_sym_3280 : Antitone e' := fun m n hmn => (h m).aux_sym_19 (h n) (mono hmn)
  have aux_sym_9193 : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, aux_sym_7861.i_sup_eq_lem_11 mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨mem_of_tendsto_nhds_lem closed (fun n => (h n).mem) (fun n => ?_) (aux_sym_7861.tendsto_nhds_lem_146 mono),
    mem_of_tendsto_nhds_lem closed (fun n => (h n).mem') (fun n => ?_) (aux_sym_7861.tendsto_nhds_lem_204 aux_sym_3280),
    ⟨aux_sym_9193, ?_⟩, fun S hS => (aux_iff_lem_1312 aux_sym_9193).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (aux_iff_lem_1312 (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [AuxStruct315.aux_eq_lem_3923 (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, aux_sym_7861.i_inf_eq_lem_11 aux_sym_3280.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [aux_sym_7861.i_sup_eq_lem_11 mono.directed_le, inf_iInf]
    exact (aux_sym_7861.tendsto_nhds_lem_146 fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (aux_sym_7861.tendsto_nhds_lem_204 fun m n hmn => inf_le_inf_left S (aux_sym_3280 hmn))
end AuxNs37

def auxDef_142 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', AuxNs37 K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.aux_decl_213 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.aux_decl_208 hb⟩

theorem i_inf_mem_lem_4 (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ auxDef_142 K)
    (anti : Antitone e) : ⨅ n, e n ∈ auxDef_142 K := by
  choose c hc using h
  exact ⟨_, (AuxNs37.i_inf_i_sup_lem closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).aux_sym_19 (hc m) (anti hmn)).symm⟩

theorem MeasurableMeasureNs8.{u} {L : Type u} [aux_sym_7861 L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : AuxStruct315.aux_decl_224 (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : AuxNs3234 Ω L),
      (∀ e ∈ auxDef_142 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.AuxNs6352 S := by
  let _ : BoundedOrder (auxDef_142 K) :=
    Subtype.boundedOrder ⟨⊤, (AuxNs37.top hb ht).symm⟩ ⟨⊥, AuxNs37.top hb ht⟩
  let _ : DistribLattice (auxDef_142 K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.aux_eq_lem_165 b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (auxDef_142 K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (auxDef_142 K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (auxDef_142 K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, aux_sym_9197, aux_sym_2752⟩ := eq_of_i_sup_lem_5 (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, AuxNs37.i_inf_i_sup_lem closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨idealDef_111 (auxDef_142 K), inferInstance, C,
    fun e he => ⟨aux_decl_217 (⟨e, he⟩ : auxDef_142 K), measurable_lem_91 _, aux_sym_9197 _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := aux_sym_2752 E
  obtain ⟨aux_sym_6691, hb2⟩ := aux_sym_2752 Eᶜ
  obtain ⟨b', aux_sym_4296⟩ := b.2
  have hc := C.of_measurable_lem_54 hE
  rw [hb1] at hc ⊢
  rw [aux_sym_4296.aux_eq_lem_4526 (hb2 ▸ aux_sym_6691.2.choose_spec.mem) hc]
  exact aux_sym_4296.cut S hS

end aux_sym_4249.AuxNs5321
