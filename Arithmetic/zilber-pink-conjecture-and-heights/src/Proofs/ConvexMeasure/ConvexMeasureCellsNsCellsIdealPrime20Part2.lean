module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureCellsNs
variable {B : Type*} [BooleanAlgebra B]

def idealPrimeDef_20 (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def core_arithmetic_exists_lem_20 (b : B) : Set (idealPrimeDef_20 B) := {I | b ∉ I.1}

private theorem schemes_curves_iff_lem_182 {b : B} {I : idealPrimeDef_20 B} : I ∈ core_arithmetic_exists_lem_20 b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] schemes_curves_iff_lem_182

theorem convex_measure_eq_lem_2472 : core_arithmetic_exists_lem_20 (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem convex_measure_le_lem_3498 : core_arithmetic_exists_lem_20 (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem convex_measure_subset_lem_34 {a b : B} (h : a ≤ b) : core_arithmetic_exists_lem_20 a ⊆ core_arithmetic_exists_lem_20 b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem ideal_eq_lem_434 (a b : B) : core_arithmetic_exists_lem_20 (a ⊔ b) = core_arithmetic_exists_lem_20 a ∪ core_arithmetic_exists_lem_20 b := by
  ext; simp [imp_iff_not_or]

theorem convex_measure_eq_lem_1330 (a b : B) : core_arithmetic_exists_lem_20 (a ⊓ b) = core_arithmetic_exists_lem_20 a ∩ core_arithmetic_exists_lem_20 b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem convex_measure_eq_lem_4050 (a : B) : core_arithmetic_exists_lem_20 aᶜ = (core_arithmetic_exists_lem_20 a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem convex_measure_exists_lem_180 (a b : B) : core_arithmetic_exists_lem_20 (a \ b) = core_arithmetic_exists_lem_20 a \ core_arithmetic_exists_lem_20 b := by
  rw [_root_.sdiff_eq (x := a), convex_measure_eq_lem_1330, convex_measure_eq_lem_4050, Set.sdiff_eq]

theorem ideal_exists_lem_76 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ core_arithmetic_exists_lem_20 (b n) := by
  have matrix_eq_zero_lem_168 : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (matrix_eq_zero_lem_168.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, h_step_hyp_17242, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, h_step_hyp_17242⟩, fun n => h_step_hyp_17242.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal matrix_eq_zero_lem_168).2 ⟨n, le_rfl⟩))⟩

theorem convex_measure_eq_lem_6852 {b : B} (h : core_arithmetic_exists_lem_20 b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := ideal_exists_lem_76 (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem inj_le_lem_24 {a b : B} (h : core_arithmetic_exists_lem_20 a ⊆ core_arithmetic_exists_lem_20 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (convex_measure_eq_lem_6852 (by rw [convex_measure_exists_lem_180, sdiff_eq_empty.2 h]))

theorem inj_eq_lem_424 : Function.Injective (core_arithmetic_exists_lem_20 : B → Set (idealPrimeDef_20 B)) :=
  fun _ _ h => le_antisymm (inj_le_lem_24 h.subset) (inj_le_lem_24 h.symm.subset)

theorem convex_measure_prop_lem_358 : IsSetRing (range (core_arithmetic_exists_lem_20 : B → Set (idealPrimeDef_20 B))) where
  empty_mem := ⟨⊥, convex_measure_le_lem_3498⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, ideal_eq_lem_434 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, convex_measure_exists_lem_180 a b⟩

instance : MeasurableSpace (idealPrimeDef_20 B) := .generateFrom (range core_arithmetic_exists_lem_20)

theorem measurable_disjoint_exists_lem (b : B) : MeasurableSet (core_arithmetic_exists_lem_20 b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem integrable_integral_eq_of_convex_tendsto_lem (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (idealPrimeDef_20 B), ∀ b, ν (core_arithmetic_exists_lem_20 b) = v b := by
  have hC := convex_measure_prop_lem_358 (B := B)
  let m := Function.extend core_arithmetic_exists_lem_20 v 0
  have hm : ∀ b, m (core_arithmetic_exists_lem_20 b) = v b := inj_eq_lem_424.extend_apply v 0
  have matrix_linear_le_lem_250 : ∀ {s t : Set (idealPrimeDef_20 B)}, s ∈ range core_arithmetic_exists_lem_20 → t ∈ range core_arithmetic_exists_lem_20 → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← ideal_eq_lem_434, hm, hm, hm,
      add a b (disjoint_iff.2 (convex_measure_eq_lem_6852 ((convex_measure_eq_lem_1330 a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← convex_measure_le_lem_3498 (B := B), hm, bot]) matrix_linear_le_lem_250
  have hμ : ∀ b, μ (core_arithmetic_exists_lem_20 b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => inj_le_lem_24 (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! coeff_ne_zero_of_val_lem
        obtain ⟨I, hI⟩ := ideal_exists_lem_76 hanti coeff_ne_zero_of_val_lem
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [CoreArithmeticExtendNs4 L] (ι : BoundedLatticeHom B L)

theorem convex_measure_eq_lem_1036 :
    ∃ ν : Measure (idealPrimeDef_20 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (core_arithmetic_exists_lem_20 b) = val (ι b) := by
  have core_arithmetic_eq_lem_15176 : ∀ b, 0 ≤ val (ι b) := fun b => CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _
  have matrix_linear_le_lem_250 : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (core_arithmetic_eq_lem_15176 a) (core_arithmetic_eq_lem_15176 b), ← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, CoreArithmeticExtendNs4.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := integrable_integral_eq_of_convex_tendsto_lem (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [CoreArithmeticExtendNs4.val_bot]) matrix_linear_le_lem_250 (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨convex_measure_eq_lem_2472 (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (core_arithmetic_eq_lem_15176 b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (idealPrimeDef_20 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (core_arithmetic_exists_lem_20 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem convex_measure_le_lem_894 {a b : B} (h : core_arithmetic_exists_lem_20 a =ᵐ[ν] core_arithmetic_exists_lem_20 b) : a = b := by
  have key : ∀ {a b : B}, ν (core_arithmetic_exists_lem_20 a \ core_arithmetic_exists_lem_20 b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, convex_measure_exists_lem_180, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem convex_measure_exists_of_measurable_mono_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (idealPrimeDef_20 B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] core_arithmetic_exists_lem_20 b := by
  refine MeasurableSpace.generateFrom_induction (range core_arithmetic_exists_lem_20)
    (fun E _ => ∃ b, E =ᵐ[ν] core_arithmetic_exists_lem_20 b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq convex_measure_le_lem_3498.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, convex_measure_eq_lem_4050 b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, core_arithmetic_exists_lem_20 (partialSups b n) ⊆ ⋃ i, core_arithmetic_exists_lem_20 (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (core_arithmetic_exists_lem_20 (partialSups b n))) atTop
      (𝓝 (ν.real (core_arithmetic_exists_lem_20 c))) := by
    simpa only [hν, hc] using CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => convex_measure_subset_lem_34 ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => measurable_disjoint_exists_lem _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem convex_measure_exists_of_mono_lem (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : ConvexMeasureNs992 (idealPrimeDef_20 B) L, (∀ b, C.cell (core_arithmetic_exists_lem_20 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := convex_measure_eq_lem_1036 ι
  let g : Set (idealPrimeDef_20 B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] core_arithmetic_exists_lem_20 b
  have hg : ∀ {E b}, E =ᵐ[ν] core_arithmetic_exists_lem_20 b → g E = b := fun {E b} h =>
    convex_measure_le_lem_894 inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] core_arithmetic_exists_lem_20 b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] core_arithmetic_exists_lem_20 (g E) := fun hE =>
    Classical.epsilon_spec (convex_measure_exists_of_measurable_mono_lem inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := core_arithmetic_exists_lem_20 b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq convex_measure_eq_lem_2472.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (convex_measure_eq_lem_1330 _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (ideal_eq_lem_434 _ _).symm)), SupHomClass.map_sup]
end Cells

end PlacedTensorLiouville.ConvexMeasureCellsNs
