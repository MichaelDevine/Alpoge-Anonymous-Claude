module

public import Proofs.Measure.MeasurableMeasureIntegrableDefs5

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5321
variable {B : Type*} [BooleanAlgebra B]

def idealDef_111 (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def aux_decl_217 (b : B) : Set (idealDef_111 B) := {I | b ∉ I.1}

private theorem aux_iff_lem_1543 {b : B} {I : idealDef_111 B} : I ∈ aux_decl_217 b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] aux_iff_lem_1543

theorem aux_eq_lem_5394 : aux_decl_217 (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem aux_eq_lem_13308 : aux_decl_217 (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem aux_subset_lem_183 {a b : B} (h : a ≤ b) : aux_decl_217 a ⊆ aux_decl_217 b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem aux_sym_9689 (a b : B) : aux_decl_217 (a ⊔ b) = aux_decl_217 a ∪ aux_decl_217 b := by
  ext; simp [imp_iff_not_or]

theorem aux_eq_lem_2921 (a b : B) : aux_decl_217 (a ⊓ b) = aux_decl_217 a ∩ aux_decl_217 b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem aux_eq_lem_8934 (a : B) : aux_decl_217 aᶜ = (aux_decl_217 a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem aux_sym_3810 (a b : B) : aux_decl_217 (a \ b) = aux_decl_217 a \ aux_decl_217 b := by
  rw [_root_.sdiff_eq (x := a), aux_eq_lem_2921, aux_eq_lem_8934, Set.sdiff_eq]

theorem aux_mem_lem_2337 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ aux_decl_217 (b n) := by
  have aux_sym_5952 : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (aux_sym_5952.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, h_step_15218, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, h_step_15218⟩, fun n => h_step_15218.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal aux_sym_5952).2 ⟨n, le_rfl⟩))⟩

theorem aux_eq_lem_14817 {b : B} (h : aux_decl_217 b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := aux_mem_lem_2337 (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem aux_le_lem_4587 {a b : B} (h : aux_decl_217 a ⊆ aux_decl_217 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (aux_eq_lem_14817 (by rw [aux_sym_3810, sdiff_eq_empty.2 h]))

theorem aux_injective_lem_310 : Function.Injective (aux_decl_217 : B → Set (idealDef_111 B)) :=
  fun _ _ h => le_antisymm (aux_le_lem_4587 h.subset) (aux_le_lem_4587 h.symm.subset)

theorem aux_lem_6307 : IsSetRing (range (aux_decl_217 : B → Set (idealDef_111 B))) where
  empty_mem := ⟨⊥, aux_eq_lem_13308⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, aux_sym_9689 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, aux_sym_3810 a b⟩

instance : MeasurableSpace (idealDef_111 B) := .generateFrom (range aux_decl_217)

theorem measurable_lem_91 (b : B) : MeasurableSet (aux_decl_217 b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem measure_eq_lem_13 (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (idealDef_111 B), ∀ b, ν (aux_decl_217 b) = v b := by
  have hC := aux_lem_6307 (B := B)
  let m := Function.extend aux_decl_217 v 0
  have hm : ∀ b, m (aux_decl_217 b) = v b := aux_injective_lem_310.extend_apply v 0
  have aux_sym_1264 : ∀ {s t : Set (idealDef_111 B)}, s ∈ range aux_decl_217 → t ∈ range aux_decl_217 → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← aux_sym_9689, hm, hm, hm,
      add a b (disjoint_iff.2 (aux_eq_lem_14817 ((aux_eq_lem_2921 a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← aux_eq_lem_13308 (B := B), hm, bot]) aux_sym_1264
  have hμ : ∀ b, μ (aux_decl_217 b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => aux_le_lem_4587 (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! aux_sym_8036
        obtain ⟨I, hI⟩ := aux_mem_lem_2337 hanti aux_sym_8036
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [aux_sym_7861 L] (ι : BoundedLatticeHom B L)

theorem measure_eq_lem_4 :
    ∃ ν : Measure (idealDef_111 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (aux_decl_217 b) = val (ι b) := by
  have aux_sym_6589 : ∀ b, 0 ≤ val (ι b) := fun b => aux_sym_7861.aux_sym_10201 _
  have aux_sym_1264 : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (aux_sym_6589 a) (aux_sym_6589 b), ← AuxStruct315.aux_sym_4634 (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, aux_sym_7861.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := measure_eq_lem_13 (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [aux_sym_7861.val_bot]) aux_sym_1264 (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨aux_eq_lem_5394 (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (aux_sym_6589 b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (idealDef_111 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (aux_decl_217 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem aux_eq_lem_3443 {a b : B} (h : aux_decl_217 a =ᵐ[ν] aux_decl_217 b) : a = b := by
  have key : ∀ {a b : B}, ν (aux_decl_217 a \ aux_decl_217 b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((aux_sym_7861.aux_eq_lem_16269 (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, aux_sym_3810, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem exists_of_measurable_i_sup_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (idealDef_111 B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] aux_decl_217 b := by
  refine MeasurableSpace.generateFrom_induction (range aux_decl_217)
    (fun E _ => ∃ b, E =ᵐ[ν] aux_decl_217 b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq aux_eq_lem_13308.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, aux_eq_lem_8934 b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, aux_decl_217 (partialSups b n) ⊆ ⋃ i, aux_decl_217 (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (aux_decl_217 (partialSups b n))) atTop
      (𝓝 (ν.real (aux_decl_217 c))) := by
    simpa only [hν, hc] using aux_sym_7861.tendsto_nhds_lem_146 (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => aux_subset_lem_183 ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => measurable_lem_91 _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem eq_of_i_sup_lem_5 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : AuxNs3234 (idealDef_111 B) L, (∀ b, C.cell (aux_decl_217 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := measure_eq_lem_4 ι
  let g : Set (idealDef_111 B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] aux_decl_217 b
  have hg : ∀ {E b}, E =ᵐ[ν] aux_decl_217 b → g E = b := fun {E b} h =>
    aux_eq_lem_3443 inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] aux_decl_217 b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] aux_decl_217 (g E) := fun hE =>
    Classical.epsilon_spec (exists_of_measurable_i_sup_lem inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := aux_decl_217 b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq aux_eq_lem_5394.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (aux_eq_lem_2921 _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (aux_sym_9689 _ _).symm)), SupHomClass.map_sup]
end Cells

end aux_sym_4249.AuxNs5321
