module

public import Proofs.Measure.MeasureIntegralFilterLe
import Proofs.Measure.MeasureInnerProdFilterEq
import Proofs.Measure.MeasurableMeasureFilter6
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Convex.ConvexMeasurableMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure AuxNs3234 (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [aux_sym_7861 L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  fld_1812 : cell Set.univ = ⊤
  measurable_fld_2 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  measurable_fld_5 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  measurable_fld_7 : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] AuxNs3234.fin
namespace AuxNs3234
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [aux_sym_7861 L] (C : AuxNs3234 Ω L)
open aux_sym_10020 aux_sym_6440
theorem aux_eq_lem_8136 : C.cell ∅ = ⊥ := aux_sym_7861.aux_eq_lem_16269 (by rw [C.measurable_fld_7 _ .empty]; simp)
theorem aux_le_lem_9417 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine AuxStruct315.aux_le_lem_4638 (sub_nonpos.2 ?_)
  rw [← C.measurable_fld_2 E F hE hF, C.measurable_fld_7 E hE, C.measurable_fld_7 _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem le_of_measurable_lem_18 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.aux_le_lem_9417 hE hF h.eventuallyLE
private theorem eq_of_measurable_lem_14 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.aux_le_lem_9417 hE hF h.le).antisymm (C.aux_le_lem_9417 hF hE h.symm.le)
private theorem aux_sym_10508 : aux_sym_127 L = C.ν.real Set.univ := by rw [aux_sym_127, ← C.fld_1812, C.measurable_fld_7 _ .univ]
private theorem of_measurable_lem_39 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.measurable_fld_2 E F hE hF, h.inter_eq, C.aux_eq_lem_8136]
theorem of_measurable_lem_54 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.of_measurable_lem_39 hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.measurable_fld_5 _ _ hE hE.compl, Set.union_compl_self, C.fld_1812]⟩
theorem i_sup_i_union_eq_of_measurable_lem_3 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have aux_sym_8596 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.measurable_fld_5 _ _ (aux_sym_8596 n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (AuxStruct315.aux_eq_lem_1841 (iSup_le fun n => C.le_of_measurable_lem_18 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.measurable_fld_7 _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.measurable_fld_7 _ (aux_sym_8596 n)).ge.trans (AuxStruct315.aux_sym_5520 (finite n))
theorem i_inf_i_inter_eq_of_measurable_lem {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have aux_sym_8596 : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.measurable_fld_2 _ _ (aux_sym_8596 n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine AuxStruct315.aux_eq_lem_1841 (le_iInf fun n => C.le_of_measurable_lem_18 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.measurable_fld_7 _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (aux_sym_8596 n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (AuxStruct315.aux_sym_5520 (finite n)).trans (C.measurable_fld_7 _ (aux_sym_8596 n)).le
private theorem le_of_measurable_lem_11 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    AuxNs639 fun a => C.cell {ω | a ≤ g ω} := by
  refine AuxNs6650.of_measure_lem_2 (fun a b hab => C.le_of_measurable_lem_18 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.measurable_fld_7 _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.aux_sym_10508
theorem aux_le_lem_8803 (f : Lp ℝ 2 C.ν) :
    AuxNs639 fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.le_of_measurable_lem_11 (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def aux_sym_5807 (f : Lp ℝ 2 C.ν) : aux_sym_6440 L := aux_sym_6440.aux_decl_157 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.aux_le_lem_8803 f)
theorem aux_le_lem_9408 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.aux_sym_5807 f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.eq_of_measurable_lem_14 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem aux_sym_217 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem aux_lem_93 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem measurable_lem_143 (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem aux_eq_lem_12203 (f g : Lp ℝ 2 C.ν) : aux_decl_825 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, aux_sym_2110⟩ := C.aux_lem_93 f
  obtain ⟨g', hg, eg⟩ := C.aux_lem_93 g
  rw [Measure.map_congr (aux_sym_2110.prodMk eg)]
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.aux_le_lem_9408 f hf aux_sym_2110,
    C.aux_le_lem_9408 g hg eg, ← C.measurable_fld_2 _ _ (aux_sym_217 hf a) (aux_sym_217 hg b), C.measurable_fld_7 _ ((aux_sym_217 hf a).inter (aux_sym_217 hg b))]
  rfl
theorem aux_eq_lem_16101 (f : Lp ℝ 2 C.ν) : (C.aux_sym_5807 f).aux_decl_3 = C.ν.map f := by
  rw [aux_decl_3, aux_eq_lem_12203, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.measurable_lem_143 f f)]
  rfl
theorem aux_lem_12941 : Isometry C.aux_sym_5807 := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [aux_sym_4449, aux_eq_lem_12203, integral_map (C.measurable_lem_143 f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem aux_sym_621 : C.aux_sym_5807 0 = 0 := by
  ext a
  rw [C.aux_le_lem_9408 0 measurable_zero (Lp.coeFn_zero ..), aux_sym_8603]
  split_ifs with h <;> simp [h, C.fld_1812, C.aux_eq_lem_8136]
private theorem nnreal_eq_lem_49 (f g : Lp ℝ 2 C.ν) : C.aux_sym_5807 (f + g) = C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g ∧
    aux_sym_6129 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.aux_sym_5807 ((a : ℝ) • f) = a • C.aux_sym_5807 f :=
  nnreal_eq_of_inner_prod_dist_lem (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.aux_lem_12941.dist_eq v w) C.aux_sym_621 trivial trivial
theorem aux_lem_8687 (f g : Lp ℝ 2 C.ν) : C.aux_sym_5807 (f + g) = C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g := (C.nnreal_eq_lem_49 f g).1
theorem eq_of_nnreal_lem_173 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.aux_sym_5807 ((c : ℝ) • f) = c • C.aux_sym_5807 f := (C.nnreal_eq_lem_49 f f).2.2 c
theorem aux_sym_8375 (f g : Lp ℝ 2 C.ν) : aux_sym_6129 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = inner ℝ f g := (C.nnreal_eq_lem_49 f g).2.1
theorem aux_lem_32421 (f : Lp ℝ 2 C.ν) : aux_sym_9799 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) := by
  rw [aux_sym_9799, ← aux_lem_8687, add_neg_cancel, aux_sym_621]
theorem aux_lem_4040 (f g : Lp ℝ 2 C.ν) : AuxNs5301 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) (C.aux_sym_5807 g) :=
  ((C.aux_lem_32421 f).aux_sym_6701 _).2 (by rw [aux_sym_8375, aux_sym_8375, inner_neg_right, add_neg_cancel])
def AuxNs6352 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem of_measurable_lem_43 {E : Set Ω} (hE : MeasurableSet E) : C.AuxNs6352 (C.cell E) := fun F hF => by
  rw [← C.measurable_fld_2 E F hE hF, ← C.measurable_fld_2 E _ hE hF.compl, ← C.measurable_fld_5 _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem aux_iff_lem_871 (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  AuxNs6650.aux_iff_lem_871 (C.of_measurable_lem_54 hE).disjoint S
private theorem le_of_measurable_lem_15 {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.measurable_fld_2 E F hE hF, C.measurable_fld_2 E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.aux_iff_lem_871 _ hF]
  exact AuxNs6650.aux_eq_lem_10423 (C.of_measurable_lem_54 hF).disjoint h (C.of_measurable_lem_43 hE F hF)
private theorem of_measurable_lem_15 (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.measurable_fld_5 E F hE hF]
  exact AuxNs6650.aux_le_lem_8746 (C.of_measurable_lem_39 hE hF h) S
private theorem measurable_measure_le_lem {S : L} (h : C.AuxNs6352 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (AuxStruct315.aux_sym_5520 inf_le_right).trans (C.measurable_fld_7 E hE).le
  obtain ⟨μ, _, hμ⟩ := measurable_measure_eq_lem C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => aux_sym_7861.aux_sym_10201 _) le
    fun E F hE hF aux_sym_9193 => by
      refine le_antisymm ?_ (C.of_measurable_lem_15 S hE hF aux_sym_9193)
      have := C.le_of_measurable_lem_15 (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left aux_sym_9193.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem integral_eq_of_measurable_measure_lem_3 {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    aux_sym_6129 (aux_sym_294 S) (C.aux_sym_5807 f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.aux_lem_93 f
  have law : (aux_sym_81 ⊥ S (C.aux_sym_5807 f)).aux_decl_3 = μ.map g := aux_eq_lem_9475 _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, aux_sym_7861.aux_eq_lem_1032, aux_eq_lem_6985, aux_sym_7861.val_bot, sub_zero, sup_bot_eq,
      C.aux_le_lem_9408 f hg e, inf_comm]
    exact hμ _ (aux_sym_217 hg a)
  have mean := aux_eq_lem_6573 ⊥ S (C.aux_sym_5807 f)
  rw [aux_eq_zero_lem_892, aux_eq_zero_lem_1076, sub_zero, aux_sym_6440.aux_sym_181, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem aux_iff_lem_110 (S : L) : C.AuxNs6352 S ↔ ∀ f, aux_sym_6440.AuxNs6352 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.measurable_measure_le_lem h
    rw [aux_sym_6440.AuxNs6352, C.integral_eq_of_measurable_measure_lem_3 le hμ, C.integral_eq_of_measurable_measure_lem_3 le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have aux_sym_8596 : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have aux_sym_2110 : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.aux_sym_5807 f).aux_decl_3 {1 / 2} = 0 := by
      rw [aux_eq_lem_16101, Measure.map_congr aux_sym_2110, Measure.map_apply aux_sym_8596 (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.aux_lem_32421 f).aux_iff_lem_110 S).1 (h f) _ atom
    rw [C.aux_le_lem_9408 f aux_sym_8596 aux_sym_2110, C.aux_le_lem_9408 (-f) aux_sym_8596.neg ((Lp.coeFn_neg f).trans aux_sym_2110.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem aux_lem_23728 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.AuxNs6352 ((z ⊞₂ C.aux_sym_5807 f).step a) :=
  (C.aux_iff_lem_110 _).2 fun k =>
    (C.aux_lem_32421 k).aux_lem_29127 (fun b => (C.aux_iff_lem_110 _).1 (h b) k) (C.aux_lem_4040 k f) a
section AuxNs4045
variable {z : aux_sym_6440 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_step_14772 hg eg
private theorem aux_eq_lem_11540 : (z ⊞₂ C.aux_sym_5807 g).aux_decl_3 = μ.map fun p => p.2 + g' p.1 := by
  have pair : aux_decl_825 z (C.aux_sym_5807 g) = μ.map fun p => (p.2, g' p.1) := eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.aux_le_lem_9408 g hg eg, inf_comm,
      ← h_step_14772 _ _ (aux_sym_217 hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [aux_eq_lem_12986, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem le_of_measurable_lem_2 (h : ∀ a, C.AuxNs6352 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.measurable_measure_le_lem (C.aux_lem_23728 h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have aux_sym_4809 := AuxNs6650.le_of_measurable_measure_lem_3 (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at aux_sym_4809
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) aux_sym_4809
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((h_step_14772 F _ hF).le.trans ?_)
    refine le_trans (AuxStruct315.aux_sym_5520 (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := aux_le_lem_6193 z (C.aux_sym_5807 g) (b - δ - s) s
    rw [sub_add_cancel, C.aux_le_lem_9408 g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.le_of_measurable_lem_18 hF (aux_sym_217 hg s) hs))).trans add
  have lim := ((AuxNs6650.tendsto_nhds_lem_43 (ρ := (z ⊞₂ C.aux_sym_5807 g).aux_decl_3) b).sub_const
    (val ((z ⊞₂ C.aux_sym_5807 g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step b))
  simp only [aux_eq_lem_3850, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, AuxStruct315.aux_le_lem_2061 (C.cell E) ((z ⊞₂ C.aux_sym_5807 g).anti (sub_le_self b pos.le))]
private theorem le_of_measurable_lem_8 (h : ∀ a, C.AuxNs6352 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.le_of_measurable_lem_2 h_step_14772 g hg eg h hE b
  have aux_sym_9187 := C.le_of_measurable_lem_2 h_step_14772 g hg eg h hE.compl b
  have parts := (AuxNs6650.aux_le_lem_8746 (C.of_measurable_lem_54 hE).disjoint ((z ⊞₂ C.aux_sym_5807 g).step b)).trans
    (AuxStruct315.aux_sym_5520 inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← aux_eq_lem_3850, C.aux_eq_lem_11540 h_step_14772 g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl aux_sym_9187))))
end AuxNs4045
theorem aux_lem_8981 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.aux_decl_3 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, aux_decl_825 (C.aux_sym_5807 f) (z ⊞₂ C.aux_sym_5807 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.measurable_measure_le_lem (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((AuxStruct315.aux_sym_5520 (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := AuxNs6650.measurable_measure_eq_lem_2 le anti (ρ := z.aux_decl_3)
    (fun a => by rw [hm a _ .univ, C.fld_1812, inf_top_eq, aux_eq_lem_3850]) (by rw [aux_eq_lem_8542, C.aux_sym_10508])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (aux_eq_lem_9475 z fun a => ?_).symm, h_step_14772, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, h_step_14772 _ _ .univ, C.fld_1812,
      top_inf_eq]
  obtain ⟨f', hf, aux_sym_2110⟩ := C.aux_lem_93 f
  obtain ⟨g', hg, eg⟩ := C.aux_lem_93 g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact aux_sym_2110.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.aux_le_lem_9408 f hf aux_sym_2110]
  exact C.le_of_measurable_lem_8 h_step_14772 g hg eg h (aux_sym_217 hf a) b
theorem aux_eq_lem_3038 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g = z ⊞₂ C.aux_sym_5807 (f + g) ∧ ∀ a, C.AuxNs6352 ((z ⊞₂ C.aux_sym_5807 f).step a) :=
  ⟨by rw [(C.aux_lem_32421 g).aux_eq_lem_3409 (fun a => (C.aux_iff_lem_110 _).1 (h a) g) (C.aux_lem_4040 g f), aux_lem_8687],
    C.aux_lem_23728 h f⟩
def aux_decl_402 {L' : Type*} [aux_sym_7861 L'] (φ : BoundedLatticeHom L L') (aux_sym_6589 : ∀ a, val (φ a) = val a) : AuxNs3234 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  fld_1812 := by rw [C.fld_1812]; exact φ.map_top'
  measurable_fld_2 E F hE hF := by rw [C.measurable_fld_2 E F hE hF]; exact φ.map_inf' _ _
  measurable_fld_5 E F hE hF := by rw [C.measurable_fld_5 E F hE hF]; exact φ.map_sup' _ _
  measurable_fld_7 E hE := by rw [aux_sym_6589, C.measurable_fld_7 E hE]
def aux_sym_254 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : AuxNs3234 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  fld_1812 := C.fld_1812
  measurable_fld_2 E F hE hF := C.measurable_fld_2 _ _ (hπ hE) (hπ hF)
  measurable_fld_5 E F hE hF := C.measurable_fld_5 _ _ (hπ hE) (hπ hF)
  measurable_fld_7 E hE := by rw [C.measurable_fld_7 _ (hπ hE), map_measureReal_apply hπ hE]
end AuxNs3234

end aux_sym_4249
