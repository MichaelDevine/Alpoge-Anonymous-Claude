module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureCellsNs
variable {B : Type*} [BooleanAlgebra B]

def idealPrimeDef_20 (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def core_arithmetic_exists_lem_20 (b : B) : Set (idealPrimeDef_20 B) := {I | b ∉ I.1}

theorem convex_measure_eq_lem_2472 : core_arithmetic_exists_lem_20 (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem convex_measure_le_lem_3498 : core_arithmetic_exists_lem_20 (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem convex_measure_subset_lem_34 {a b : B} (h : a ≤ b) : core_arithmetic_exists_lem_20 a ⊆ core_arithmetic_exists_lem_20 b := fun I ha hb => ha (I.1.lower h hb)

theorem ideal_eq_lem_434 (a b : B) : core_arithmetic_exists_lem_20 (a ⊔ b) = core_arithmetic_exists_lem_20 a ∪ core_arithmetic_exists_lem_20 b := by
  ext I
  simp only [core_arithmetic_exists_lem_20, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem convex_measure_eq_lem_1330 (a b : B) : core_arithmetic_exists_lem_20 (a ⊓ b) = core_arithmetic_exists_lem_20 a ∩ core_arithmetic_exists_lem_20 b :=
  (subset_inter (convex_measure_subset_lem_34 inf_le_left) (convex_measure_subset_lem_34 inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem convex_measure_eq_lem_4050 (a : B) : core_arithmetic_exists_lem_20 aᶜ = (core_arithmetic_exists_lem_20 a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (convex_measure_eq_lem_1330 _ _).symm.trans (by rw [inf_compl_eq_bot, convex_measure_le_lem_3498, bot_eq_empty])
  · exact (ideal_eq_lem_434 _ _).symm.trans (by rw [sup_compl_eq_top, convex_measure_eq_lem_2472, top_eq_univ])

theorem convex_measure_exists_lem_180 (a b : B) : core_arithmetic_exists_lem_20 (a \ b) = core_arithmetic_exists_lem_20 a \ core_arithmetic_exists_lem_20 b := by
  rw [_root_.sdiff_eq, convex_measure_eq_lem_1330, convex_measure_eq_lem_4050, Set.sdiff_eq]

theorem ideal_exists_lem_76 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ core_arithmetic_exists_lem_20 (b n) := by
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

theorem convex_measure_eq_lem_6852 {b : B} (h : core_arithmetic_exists_lem_20 b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := ideal_exists_lem_76 (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem inj_le_lem_24 {a b : B} (h : core_arithmetic_exists_lem_20 a ⊆ core_arithmetic_exists_lem_20 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (convex_measure_eq_lem_6852 (by rw [convex_measure_exists_lem_180, Set.sdiff_eq_empty.2 h]))

theorem inj_eq_lem_424 : Function.Injective (core_arithmetic_exists_lem_20 : B → Set (idealPrimeDef_20 B)) :=
  fun _ _ h => (inj_le_lem_24 h.le).antisymm (inj_le_lem_24 h.ge)

theorem convex_measure_prop_lem_358 : IsSetRing (range (core_arithmetic_exists_lem_20 : B → Set (idealPrimeDef_20 B))) where
  empty_mem := ⟨⊥, convex_measure_le_lem_3498⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, ideal_eq_lem_434 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, convex_measure_exists_lem_180 a b⟩

instance : MeasurableSpace (idealPrimeDef_20 B) := .generateFrom (range core_arithmetic_exists_lem_20)

theorem measurable_disjoint_exists_lem (b : B) : MeasurableSet (core_arithmetic_exists_lem_20 b) := .basic _ ⟨b, rfl⟩

theorem integrable_integral_eq_of_convex_tendsto_lem (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (idealPrimeDef_20 B), ∀ b, ν (core_arithmetic_exists_lem_20 b) = v b := by
  have inv : ∀ b : B, Function.invFun core_arithmetic_exists_lem_20 (core_arithmetic_exists_lem_20 b) = b := Function.leftInverse_invFun inj_eq_lem_424
  let m : AddContent ℝ≥0∞ (range (core_arithmetic_exists_lem_20 : B → Set (idealPrimeDef_20 B))) :=
    convex_measure_prop_lem_358.addContent_of_union (fun s => v (Function.invFun core_arithmetic_exists_lem_20 s))
      (by rw [← convex_measure_le_lem_3498, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← ideal_eq_lem_434, inv, inv, inv]
        exact add a b (disjoint_iff.2 (convex_measure_eq_lem_6852 (by rw [convex_measure_eq_lem_1330, h.inter_eq]))))
  have hm : ∀ b, m (core_arithmetic_exists_lem_20 b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum convex_measure_prop_lem_358 fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero convex_measure_prop_lem_358 m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => core_arithmetic_exists_lem_20 (b n) := funext fun n => (hb n).symm
      have prop_fld_626 : Antitone b := fun i j h => inj_le_lem_24 (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := ideal_exists_lem_76 prop_fld_626 ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((prop_fld_626 hk).trans_eq hn), bot]
  exact ⟨m.measure convex_measure_prop_lem_358.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq convex_measure_prop_lem_358.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CoreArithmeticExtendNs4 L] (ι : BoundedLatticeHom B L)

theorem convex_measure_eq_lem_1036 : ∃ ν : Measure (idealPrimeDef_20 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (core_arithmetic_exists_lem_20 b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := integrable_integral_eq_of_convex_tendsto_lem (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CoreArithmeticExtendNs4.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CoreArithmeticExtendNs4.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← convex_measure_eq_lem_2472, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (idealPrimeDef_20 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (core_arithmetic_exists_lem_20 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem convex_measure_le_lem_894 {a b : B} (h : core_arithmetic_exists_lem_20 a =ᵐ[ν] core_arithmetic_exists_lem_20 b) : a = b := by
  have le : ∀ {a b : B}, core_arithmetic_exists_lem_20 a ≤ᵐ[ν] core_arithmetic_exists_lem_20 b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_).trans ι.map_bot'.symm))
    rw [← hν, convex_measure_exists_lem_180, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem convex_measure_exists_of_measurable_mono_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (idealPrimeDef_20 B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] core_arithmetic_exists_lem_20 b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [convex_measure_le_lem_3498]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [convex_measure_eq_lem_4050]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, core_arithmetic_exists_lem_20 (b n) = ⋃ n, core_arithmetic_exists_lem_20 (partialSups b n) := by
      refine (iUnion_mono fun n => convex_measure_subset_lem_34 (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => core_arithmetic_exists_lem_20 (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, ideal_eq_lem_434]
        exact union_subset ih (subset_iUnion (fun n => core_arithmetic_exists_lem_20 (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => core_arithmetic_exists_lem_20 (partialSups b n)) fun _ _ h => convex_measure_subset_lem_34 (mono h))
    have lim' := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => convex_measure_subset_lem_34 (le n)) ?_
      (MeasurableSet.iUnion fun n => measurable_disjoint_exists_lem _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem convex_measure_exists_of_mono_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : ConvexMeasureNs992 (idealPrimeDef_20 B) L, (∀ b, C.cell (core_arithmetic_exists_lem_20 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := convex_measure_eq_lem_1036 ι
  have rep : ∀ E : Set (idealPrimeDef_20 B), ∃ b, MeasurableSet E → E =ᵐ[ν] core_arithmetic_exists_lem_20 b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (convex_measure_exists_of_measurable_mono_lem inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (idealPrimeDef_20 B)} {b : B}, MeasurableSet E → E =ᵐ[ν] core_arithmetic_exists_lem_20 b → r E = b := fun hE h =>
    convex_measure_le_lem_894 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurable_disjoint_exists_lem b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ convex_measure_eq_lem_2472.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (convex_measure_eq_lem_1330 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (ideal_eq_lem_434 (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end PlacedTensorLiouville.ConvexMeasureCellsNs
