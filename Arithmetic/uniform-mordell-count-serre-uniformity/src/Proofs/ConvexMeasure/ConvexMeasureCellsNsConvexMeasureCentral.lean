module

public import Proofs.ConvexMeasure.ConvexMeasureCellsNsCellsIdealPrime20

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureCellsNs
variable {L : Type*} [CoreArithmeticExtendNs4 L] {K : Sublattice L}

structure ConvexMeasureCentralNs (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem convex_measure_iff_of_disjoint_lem_2 {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CoreArithmeticExtendNs4.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace ConvexMeasureCentralNs
variable {e e' f f' : L}

theorem symm (h : ConvexMeasureCentralNs K e e') : ConvexMeasureCentralNs K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : ConvexMeasureCentralNs K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem convex_measure_le_of_disjoint_lem (h : ConvexMeasureCentralNs K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem convex_measure_eq_lem_2068 (h : ConvexMeasureCentralNs K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (h.convex_measure_le_of_disjoint_lem hf c.disjoint.symm) ?_
  have h₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 e f
  have h₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem norm_sum_le_lem (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') (le : e ≤ f) : f' ≤ e' :=
  h.convex_measure_le_of_disjoint_lem g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem convex_measure_eq_lem_88 (h : ConvexMeasureCentralNs K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem convex_measure_prop_lem_8 (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') : ConvexMeasureCentralNs K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.convex_measure_eq_lem_88 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem abs_eq_lem_14 (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') : ConvexMeasureCentralNs K (e ⊔ f) (e' ⊓ f') := (h.symm.convex_measure_prop_lem_8 g.symm).symm

theorem convex_measure_prop_of_mono_lem (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, ConvexMeasureCentralNs K (e n) (e' n))
    (mono : Monotone e) : ConvexMeasureCentralNs K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).norm_sum_le_lem (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_2212 anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (convex_measure_iff_of_disjoint_lem_2 compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CoreArithmeticExtendNs4.tendsto_eq_lem_404 anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (iInf_le e' n)]; linarith⟩
  · have up := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (convex_measure_iff_of_disjoint_lem_2 (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end ConvexMeasureCentralNs

def convexMeasureDef_30 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', ConvexMeasureCentralNs K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.abs_eq_lem_14 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.convex_measure_prop_lem_8 g⟩

theorem convex_measure_mem_lem_320 (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ convexMeasureDef_30 K)
    (anti : Antitone e) : ⨅ n, e n ∈ convexMeasureDef_30 K := by
  choose e' he using h
  exact ⟨_, (ConvexMeasureCentralNs.convex_measure_prop_of_mono_lem closed (fun n => (he n).symm) fun m n l => (he n).norm_sum_le_lem (he m) (anti l)).symm⟩

theorem ConvexMeasureNs248.{u} {L : Type u} [CoreArithmeticExtendNs4 L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : ConvexMeasureNs992 Ω L),
      (∀ e ∈ convexMeasureDef_30 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.ConvexMeasureShiftNs2 S := by
  let _ : BoundedOrder (convexMeasureDef_30 K) := Subtype.boundedOrder ⟨_, (ConvexMeasureCentralNs.top hb ht).symm⟩ ⟨_, ConvexMeasureCentralNs.top hb ht⟩
  let _ : DistribLattice (convexMeasureDef_30 K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.convex_measure_eq_lem_88 hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (convexMeasureDef_30 K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (convexMeasureDef_30 K)
  let ι : BoundedLatticeHom (convexMeasureDef_30 K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := convex_measure_exists_of_mono_lem (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, ConvexMeasureCentralNs.convex_measure_prop_of_mono_lem closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurable_disjoint_exists_lem (⟨e, he⟩ : convexMeasureDef_30 K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.measurable_eq_lem_244 hE
  rw [h₁, h₂] at compl ⊢
  exact he.convex_measure_eq_lem_2068 hf.mem compl ▸ he.cut S hS

end PlacedTensorLiouville.ConvexMeasureCellsNs
