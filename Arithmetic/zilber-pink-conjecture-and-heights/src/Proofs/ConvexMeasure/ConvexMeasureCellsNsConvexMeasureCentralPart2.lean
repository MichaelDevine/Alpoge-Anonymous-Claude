module

public import Proofs.ConvexMeasure.ConvexMeasureCellsNsCellsIdealPrime20Part2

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

private theorem convex_measure_eq_zero_lem_1052 {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b
  rwa [h.eq_bot, CoreArithmeticExtendNs4.val_bot, add_zero] at this

private theorem convex_measure_mem_of_tendsto_abs_lem (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, ConvexMeasureNs2062.convexMeasureDef_34 b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem convex_measure_iff_of_disjoint_lem_2 {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← convex_measure_eq_zero_lem_1052 (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace ConvexMeasureCentralNs
variable {e e' f f' : L}

theorem symm (h : ConvexMeasureCentralNs K e e') : ConvexMeasureCentralNs K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : ConvexMeasureCentralNs K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem convex_measure_le_of_disjoint_lem (h : ConvexMeasureCentralNs K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem convex_measure_eq_lem_2068 (h : ConvexMeasureCentralNs K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (h.convex_measure_le_of_disjoint_lem hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [convex_measure_eq_zero_lem_1052 c.disjoint, convex_measure_eq_zero_lem_1052 h.isCompl.disjoint] at this
  linarith

theorem norm_sum_le_lem (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') (le : e ≤ f) : f' ≤ e' :=
  h.convex_measure_le_of_disjoint_lem g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem convex_measure_eq_lem_88 (h : ConvexMeasureCentralNs K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem convex_measure_prop_lem_8 (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') : ConvexMeasureCentralNs K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.convex_measure_eq_lem_88 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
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

theorem abs_eq_lem_14 (h : ConvexMeasureCentralNs K e e') (g : ConvexMeasureCentralNs K f f') : ConvexMeasureCentralNs K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.convex_measure_prop_lem_8 g.symm).symm

theorem convex_measure_prop_of_mono_lem (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, ConvexMeasureCentralNs K (e n) (e' n))
    (mono : Monotone e) : ConvexMeasureCentralNs K (⨆ n, e n) (⨅ n, e' n) := by
  have prop_fld_626 : Antitone e' := fun m n hmn => (h m).norm_sum_le_lem (h n) (mono hmn)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨convex_measure_mem_of_tendsto_abs_lem closed (fun n => (h n).mem) (fun n => ?_) (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono),
    convex_measure_mem_of_tendsto_abs_lem closed (fun n => (h n).mem') (fun n => ?_) (CoreArithmeticExtendNs4.tendsto_eq_lem_404 prop_fld_626),
    ⟨lin_indep_submodule_disjoint_exists_lem, ?_⟩, fun S hS => (convex_measure_iff_of_disjoint_lem_2 lin_indep_submodule_disjoint_exists_lem).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (convex_measure_iff_of_disjoint_lem_2 (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, CoreArithmeticExtendNs4.convex_measure_eq_lem_2212 prop_fld_626.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le, inf_iInf]
    exact (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (CoreArithmeticExtendNs4.tendsto_eq_lem_404 fun m n hmn => inf_le_inf_left S (prop_fld_626 hmn))
end ConvexMeasureCentralNs

def convexMeasureDef_30 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', ConvexMeasureCentralNs K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.abs_eq_lem_14 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.convex_measure_prop_lem_8 hb⟩

theorem convex_measure_mem_lem_320 (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ convexMeasureDef_30 K)
    (anti : Antitone e) : ⨅ n, e n ∈ convexMeasureDef_30 K := by
  choose c hc using h
  exact ⟨_, (ConvexMeasureCentralNs.convex_measure_prop_of_mono_lem closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).norm_sum_le_lem (hc m) (anti hmn)).symm⟩

theorem ConvexMeasureNs248.{u} {L : Type u} [CoreArithmeticExtendNs4 L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : ConvexMeasureNs992 Ω L),
      (∀ e ∈ convexMeasureDef_30 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.ConvexMeasureShiftNs2 S := by
  let _ : BoundedOrder (convexMeasureDef_30 K) :=
    Subtype.boundedOrder ⟨⊤, (ConvexMeasureCentralNs.top hb ht).symm⟩ ⟨⊥, ConvexMeasureCentralNs.top hb ht⟩
  let _ : DistribLattice (convexMeasureDef_30 K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.convex_measure_eq_lem_88 b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (convexMeasureDef_30 K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (convexMeasureDef_30 K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (convexMeasureDef_30 K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, val_fld_5610, val_fld_1540⟩ := convex_measure_exists_of_mono_lem (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, ConvexMeasureCentralNs.convex_measure_prop_of_mono_lem closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨idealPrimeDef_20 (convexMeasureDef_30 K), inferInstance, C,
    fun e he => ⟨core_arithmetic_exists_lem_20 (⟨e, he⟩ : convexMeasureDef_30 K), measurable_disjoint_exists_lem _, val_fld_5610 _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := val_fld_1540 E
  obtain ⟨polynomial_rings_eq_lem_4406, hb2⟩ := val_fld_1540 Eᶜ
  obtain ⟨b', prop_fld_860⟩ := b.2
  have hc := C.measurable_eq_lem_244 hE
  rw [hb1] at hc ⊢
  rw [prop_fld_860.convex_measure_eq_lem_2068 (hb2 ▸ polynomial_rings_eq_lem_4406.2.choose_spec.mem) hc]
  exact prop_fld_860.cut S hS

end PlacedTensorLiouville.ConvexMeasureCellsNs
