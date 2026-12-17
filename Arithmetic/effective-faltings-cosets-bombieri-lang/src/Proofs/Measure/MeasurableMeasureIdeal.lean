module

public import Proofs.Measure.MeasurableMeasureIntegralDefs2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5321
variable {B : Type*} [BooleanAlgebra B]

def idealDef_111 (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def aux_decl_217 (b : B) : Set (idealDef_111 B) := {I | b ∉ I.1}

theorem aux_eq_lem_5394 : aux_decl_217 (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem aux_eq_lem_13308 : aux_decl_217 (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem aux_subset_lem_183 {a b : B} (h : a ≤ b) : aux_decl_217 a ⊆ aux_decl_217 b := fun I ha hb => ha (I.1.lower h hb)

theorem aux_sym_9689 (a b : B) : aux_decl_217 (a ⊔ b) = aux_decl_217 a ∪ aux_decl_217 b := by
  ext I
  simp only [aux_decl_217, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem aux_eq_lem_2921 (a b : B) : aux_decl_217 (a ⊓ b) = aux_decl_217 a ∩ aux_decl_217 b :=
  (subset_inter (aux_subset_lem_183 inf_le_left) (aux_subset_lem_183 inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem aux_eq_lem_8934 (a : B) : aux_decl_217 aᶜ = (aux_decl_217 a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (aux_eq_lem_2921 _ _).symm.trans (by rw [inf_compl_eq_bot, aux_eq_lem_13308, bot_eq_empty])
  · exact (aux_sym_9689 _ _).symm.trans (by rw [sup_compl_eq_top, aux_eq_lem_5394, top_eq_univ])

theorem aux_sym_3810 (a b : B) : aux_decl_217 (a \ b) = aux_decl_217 a \ aux_decl_217 b := by
  rw [_root_.sdiff_eq, aux_eq_lem_2921, aux_eq_lem_8934, Set.sdiff_eq]

theorem aux_mem_lem_2337 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ aux_decl_217 (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem aux_eq_lem_14817 {b : B} (h : aux_decl_217 b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := aux_mem_lem_2337 (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem aux_le_lem_4587 {a b : B} (h : aux_decl_217 a ⊆ aux_decl_217 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (aux_eq_lem_14817 (by rw [aux_sym_3810, Set.sdiff_eq_empty.2 h]))

theorem aux_injective_lem_310 : Function.Injective (aux_decl_217 : B → Set (idealDef_111 B)) :=
  fun _ _ h => (aux_le_lem_4587 h.le).antisymm (aux_le_lem_4587 h.ge)

theorem aux_lem_6307 : IsSetRing (range (aux_decl_217 : B → Set (idealDef_111 B))) where
  empty_mem := ⟨⊥, aux_eq_lem_13308⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, aux_sym_9689 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, aux_sym_3810 a b⟩

instance : MeasurableSpace (idealDef_111 B) := .generateFrom (range aux_decl_217)

theorem measurable_lem_91 (b : B) : MeasurableSet (aux_decl_217 b) := .basic _ ⟨b, rfl⟩

theorem measure_eq_lem_13 (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (idealDef_111 B), ∀ b, ν (aux_decl_217 b) = v b := by
  have inv : ∀ b : B, Function.invFun aux_decl_217 (aux_decl_217 b) = b := Function.leftInverse_invFun aux_injective_lem_310
  let m : AddContent ℝ≥0∞ (range (aux_decl_217 : B → Set (idealDef_111 B))) :=
    aux_lem_6307.addContent_of_union (fun s => v (Function.invFun aux_decl_217 s))
      (by rw [← aux_eq_lem_13308, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← aux_sym_9689, inv, inv, inv]
        exact add a b (disjoint_iff.2 (aux_eq_lem_14817 (by rw [aux_eq_lem_2921, h.inter_eq]))))
  have hm : ∀ b, m (aux_decl_217 b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum aux_lem_6307 fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero aux_lem_6307 m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => aux_decl_217 (b n) := funext fun n => (hb n).symm
      have aux_sym_3280 : Antitone b := fun i j h => aux_le_lem_4587 (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := aux_mem_lem_2337 aux_sym_3280 ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((aux_sym_3280 hk).trans_eq hn), bot]
  exact ⟨m.measure aux_lem_6307.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq aux_lem_6307.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [aux_sym_7861 L] (ι : BoundedLatticeHom B L)

theorem measure_eq_lem_4 : ∃ ν : Measure (idealDef_111 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (aux_decl_217 b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := measure_eq_lem_13 (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, aux_sym_7861.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := AuxStruct315.aux_sym_4634 (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, aux_sym_7861.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (aux_sym_7861.aux_sym_10201 _) (aux_sym_7861.aux_sym_10201 _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← aux_eq_lem_5394, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (aux_sym_7861.aux_sym_10201 _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (idealDef_111 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (aux_decl_217 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem aux_eq_lem_3443 {a b : B} (h : aux_decl_217 a =ᵐ[ν] aux_decl_217 b) : a = b := by
  have le : ∀ {a b : B}, aux_decl_217 a ≤ᵐ[ν] aux_decl_217 b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((aux_sym_7861.aux_eq_lem_16269 ?_).trans ι.map_bot'.symm))
    rw [← hν, aux_sym_3810, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem exists_of_measurable_i_sup_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (idealDef_111 B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] aux_decl_217 b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [aux_eq_lem_13308]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [aux_eq_lem_8934]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, aux_decl_217 (b n) = ⋃ n, aux_decl_217 (partialSups b n) := by
      refine (iUnion_mono fun n => aux_subset_lem_183 (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => aux_decl_217 (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, aux_sym_9689]
        exact union_subset ih (subset_iUnion (fun n => aux_decl_217 (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => aux_decl_217 (partialSups b n)) fun _ _ h => aux_subset_lem_183 (mono h))
    have lim' := aux_sym_7861.tendsto_nhds_lem_146 (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => aux_subset_lem_183 (le n)) ?_
      (MeasurableSet.iUnion fun n => measurable_lem_91 _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem eq_of_i_sup_lem_5 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : AuxNs3234 (idealDef_111 B) L, (∀ b, C.cell (aux_decl_217 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := measure_eq_lem_4 ι
  have rep : ∀ E : Set (idealDef_111 B), ∃ b, MeasurableSet E → E =ᵐ[ν] aux_decl_217 b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (exists_of_measurable_i_sup_lem inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (idealDef_111 B)} {b : B}, MeasurableSet E → E =ᵐ[ν] aux_decl_217 b → r E = b := fun hE h =>
    aux_eq_lem_3443 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurable_lem_91 b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ aux_eq_lem_5394.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (aux_eq_lem_2921 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (aux_sym_9689 (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end aux_sym_4249.AuxNs5321
