module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart18
import Proofs.ConvexMeasure.ConvexMeasureNs2146LevelTop
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableExpAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure ConvexMeasureNs992 (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CoreArithmeticExtendNs4 L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  prop_fld_1436 : cell Set.univ = ⊤
  measurable_eq_fld : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  measurable_eq_fld_2 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  measurable_eq_fld_4 : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] ConvexMeasureNs992.fin
namespace ConvexMeasureNs992
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 Ω L)
open CoreArithmeticNs3666 FilteredRingGrading
theorem measurable_le_lem_26 : C.cell ∅ = ⊥ := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [C.measurable_eq_fld_4 _ .empty]; simp)
theorem convex_measure_le_of_measurable_lem_48 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_1886 (sub_nonpos.2 ?_)
  rw [← C.measurable_eq_fld E F hE hF, C.measurable_eq_fld_4 E hE, C.measurable_eq_fld_4 _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem convex_measure_le_of_measurable_lem_56 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE
private theorem convex_measure_eq_of_measurable_lem_92 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.convex_measure_le_of_measurable_lem_48 hE hF h.le).antisymm (C.convex_measure_le_of_measurable_lem_48 hF hE h.symm.le)
private theorem sum_mem_lem_2074 : mass_2 L = C.ν.real Set.univ := by rw [mass_2, ← C.prop_fld_1436, C.measurable_eq_fld_4 _ .univ]
private theorem disjoint_prop_of_measurable_lem {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.measurable_eq_fld E F hE hF, h.inter_eq, C.measurable_le_lem_26]
theorem measurable_eq_lem_244 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjoint_prop_of_measurable_lem hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.measurable_eq_fld_2 _ _ hE hE.compl, Set.union_compl_self, C.prop_fld_1436]⟩
theorem measurable_eq_lem_168 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.measurable_eq_fld_2 _ _ (measurable_exp_eq_of_cont_lem_2 n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (iSup_le fun n => C.convex_measure_le_of_measurable_lem_56 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.measurable_eq_fld_4 _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 n)).ge.trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (finite n))
theorem measurable_eq_lem_28 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.measurable_eq_fld _ _ (measurable_exp_eq_of_cont_lem_2 n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf fun n => C.convex_measure_le_of_measurable_lem_56 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.measurable_eq_fld_4 _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurable_exp_eq_of_cont_lem_2 n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (finite n)).trans (C.measurable_eq_fld_4 _ (measurable_exp_eq_of_cont_lem_2 n)).le
private theorem abs_le_of_measurable_lem_12 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    ConvexMeasureRingNs fun a => C.cell {ω | a ≤ g ω} := by
  refine ConvexMeasureNs2146.convex_measure_prop_of_integrable_lem_2 (fun a b hab => C.convex_measure_le_of_measurable_lem_56 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.measurable_eq_fld_4 _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.sum_mem_lem_2074
theorem measurable_abs_le_lem_36 (f : Lp ℝ 2 C.ν) :
    ConvexMeasureRingNs fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.abs_le_of_measurable_lem_12 (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def core_arithmetic_eq_of_matrix_lem_476 (f : Lp ℝ 2 C.ν) : FilteredRingGrading L := FilteredRingGrading.convexMeasureDef_16 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.measurable_abs_le_lem_36 f)
theorem abs_le_of_measurable_lem_14 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.core_arithmetic_eq_of_matrix_lem_476 f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.convex_measure_eq_of_measurable_lem_92 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem artinGaloisDef_40 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem core_arithmetic_exists_of_abs_lem (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem measurable_eq_lem_206 (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem convex_measure_eq_lem_5562 (f g : Lp ℝ 2 C.ν) : complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  obtain ⟨g', hg, eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  rw [Measure.map_congr (coreArithmeticDef_570.prodMk eg)]
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.abs_le_of_measurable_lem_14 f hf coreArithmeticDef_570,
    C.abs_le_of_measurable_lem_14 g hg eg, ← C.measurable_eq_fld _ _ (artinGaloisDef_40 hf a) (artinGaloisDef_40 hg b), C.measurable_eq_fld_4 _ ((artinGaloisDef_40 hf a).inter (artinGaloisDef_40 hg b))]
  rfl
theorem measurable_eq_lem_242 (f : Lp ℝ 2 C.ν) : (C.core_arithmetic_eq_of_matrix_lem_476 f).schemes_curves_eq_lem_2 = C.ν.map f := by
  rw [schemes_curves_eq_lem_2, convex_measure_eq_lem_5562, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.measurable_eq_lem_206 f f)]
  rfl
theorem convex_measure_eq_zero_lem_458 : Isometry C.core_arithmetic_eq_of_matrix_lem_476 := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [integral_eq_lem_174, convex_measure_eq_lem_5562, integral_map (C.measurable_eq_lem_206 f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem convex_measure_eq_zero_lem_44 : C.core_arithmetic_eq_of_matrix_lem_476 0 = 0 := by
  ext a
  rw [C.abs_le_of_measurable_lem_14 0 measurable_zero (Lp.coeFn_zero ..), convex_measure_ne_zero_lem_168]
  split_ifs with h <;> simp [h, C.prop_fld_1436, C.measurable_le_lem_26]
private theorem convex_measure_eq_lem_3682 (f g : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 (f + g) = C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g ∧
    tensorLiouvilleDef_126 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.core_arithmetic_eq_of_matrix_lem_476 ((a : ℝ) • f) = a • C.core_arithmetic_eq_of_matrix_lem_476 f :=
  convex_measure_eq_lem_2752 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.convex_measure_eq_zero_lem_458.dist_eq v w) C.convex_measure_eq_zero_lem_44 trivial trivial
theorem convex_measure_eq_lem_2026 (f g : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 (f + g) = C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g := (C.convex_measure_eq_lem_3682 f g).1
theorem convex_measure_eq_lem_2470 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 ((c : ℝ) • f) = c • C.core_arithmetic_eq_of_matrix_lem_476 f := (C.convex_measure_eq_lem_3682 f f).2.2 c
theorem convex_measure_eq_lem_5704 (f g : Lp ℝ 2 C.ν) : tensorLiouvilleDef_126 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = inner ℝ f g := (C.convex_measure_eq_lem_3682 f g).2.1
theorem convex_measure_eq_lem_7482 (f : Lp ℝ 2 C.ν) : ConvexMeasureShiftNs (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) := by
  rw [ConvexMeasureShiftNs, ← convex_measure_eq_lem_2026, add_neg_cancel, convex_measure_eq_zero_lem_44]
theorem convex_measure_eq_lem_966 (f g : Lp ℝ 2 C.ν) : WittSubspacePointsNs4 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) (C.core_arithmetic_eq_of_matrix_lem_476 g) :=
  ((C.convex_measure_eq_lem_7482 f).polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_5704, convex_measure_eq_lem_5704, inner_neg_right, add_neg_cancel])
def ConvexMeasureShiftNs2 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem measurable_iff_lem_8 {E : Set Ω} (hE : MeasurableSet E) : C.ConvexMeasureShiftNs2 (C.cell E) := fun F hF => by
  rw [← C.measurable_eq_fld E F hE hF, ← C.measurable_eq_fld E _ hE hF.compl, ← C.measurable_eq_fld_2 _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem convex_measure_iff_of_measurable_lem (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  ConvexMeasureNs2146.convex_measure_iff_of_measurable_lem (C.measurable_eq_lem_244 hE).disjoint S
private theorem convex_measure_le_of_measurable_lem_46 {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.measurable_eq_fld E F hE hF, C.measurable_eq_fld E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.convex_measure_iff_of_measurable_lem _ hF]
  exact ConvexMeasureNs2146.convex_measure_eq_of_disjoint_lem_44 (C.measurable_eq_lem_244 hF).disjoint h (C.measurable_iff_lem_8 hE F hF)
private theorem convex_measure_le_of_measurable_disjoint_lem (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.measurable_eq_fld_2 E F hE hF]
  exact ConvexMeasureNs2146.convex_measure_le_of_disjoint_lem_12 (C.disjoint_prop_of_measurable_lem hE hF h) S
private theorem measurable_le_lem_60 {S : L} (h : C.ConvexMeasureShiftNs2 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (ConvexMeasureNs2062.convex_measure_le_lem_2072 inf_le_right).trans (C.measurable_eq_fld_4 E hE).le
  obtain ⟨μ, _, hμ⟩ := measurable_eq_of_disjoint_lem C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) le
    fun E F hE hF lin_indep_submodule_disjoint_exists_lem => by
      refine le_antisymm ?_ (C.convex_measure_le_of_measurable_disjoint_lem S hE hF lin_indep_submodule_disjoint_exists_lem)
      have := C.convex_measure_le_of_measurable_lem_46 (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left lin_indep_submodule_disjoint_exists_lem.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem integral_eq_of_measurable_lem_18 {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    tensorLiouvilleDef_126 (propIndicator S) (C.core_arithmetic_eq_of_matrix_lem_476 f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.core_arithmetic_exists_of_abs_lem f
  have law : (tensor_liouville_le_lem_2 ⊥ S (C.core_arithmetic_eq_of_matrix_lem_476 f)).schemes_curves_eq_lem_2 = μ.map g := convex_measure_eq_lem_4284 _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CoreArithmeticExtendNs4.convex_measure_eq_lem_496, convex_measure_mem_lem_240, CoreArithmeticExtendNs4.val_bot, sub_zero, sup_bot_eq,
      C.abs_le_of_measurable_lem_14 f hg e, inf_comm]
    exact hμ _ (artinGaloisDef_40 hg a)
  have mean := integral_le_lem_54 ⊥ S (C.core_arithmetic_eq_of_matrix_lem_476 f)
  rw [convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, sub_zero, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem convex_measure_iff_lem_22 (S : L) : C.ConvexMeasureShiftNs2 S ↔ ∀ f, FilteredRingGrading.ConvexMeasureShiftNs2 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.measurable_le_lem_60 h
    rw [FilteredRingGrading.ConvexMeasureShiftNs2, C.integral_eq_of_measurable_lem_18 le hμ, C.integral_eq_of_measurable_lem_18 le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have measurable_exp_eq_of_cont_lem_2 : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have coreArithmeticDef_570 : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.core_arithmetic_eq_of_matrix_lem_476 f).schemes_curves_eq_lem_2 {1 / 2} = 0 := by
      rw [measurable_eq_lem_242, Measure.map_congr coreArithmeticDef_570, Measure.map_apply measurable_exp_eq_of_cont_lem_2 (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.convex_measure_eq_lem_7482 f).convex_measure_iff_lem_22 S).1 (h f) _ atom
    rw [C.abs_le_of_measurable_lem_14 f measurable_exp_eq_of_cont_lem_2 coreArithmeticDef_570, C.abs_le_of_measurable_lem_14 (-f) measurable_exp_eq_of_cont_lem_2.neg ((Lp.coeFn_neg f).trans coreArithmeticDef_570.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem convex_measure_prop_lem_1260 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.ConvexMeasureShiftNs2 ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f).step a) :=
  (C.convex_measure_iff_lem_22 _).2 fun k =>
    (C.convex_measure_eq_lem_7482 k).convex_measure_eq_lem_6714 (fun b => (C.convex_measure_iff_lem_22 _).1 (h b) k) (C.convex_measure_eq_lem_966 k f) a
section ConvexMeasureIndexNs2
variable {z : FilteredRingGrading L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_hyp_40 hg eg
private theorem convex_measure_eq_lem_5226 : (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).schemes_curves_eq_lem_2 = μ.map fun p => p.2 + g' p.1 := by
  have pair : complex_analytic_eq_lem_698 z (C.core_arithmetic_eq_of_matrix_lem_476 g) = μ.map fun p => (p.2, g' p.1) := convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.abs_le_of_measurable_lem_14 g hg eg, inf_comm,
      ← h_measurable_hyp_40 _ _ (artinGaloisDef_40 hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [convex_measure_eq_zero_lem_898, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem abs_le_of_measurable_lem_4 (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.measurable_le_lem_60 (C.convex_measure_prop_lem_1260 h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have IsSumMemPred8 := ConvexMeasureNs2146.abs_le_of_measurable_lem_2 (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at IsSumMemPred8
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) IsSumMemPred8
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((h_measurable_hyp_40 F _ hF).le.trans ?_)
    refine le_trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := convex_measure_le_lem_2472 z (C.core_arithmetic_eq_of_matrix_lem_476 g) (b - δ - s) s
    rw [sub_add_cancel, C.abs_le_of_measurable_lem_14 g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.convex_measure_le_of_measurable_lem_56 hF (artinGaloisDef_40 hg s) hs))).trans add
  have lim := ((ConvexMeasureNs2146.tendsto_eq_lem_74 (ρ := (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).schemes_curves_eq_lem_2) b).sub_const
    (val ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b))
  simp only [convex_measure_eq_lem_1800, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (C.cell E) ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).anti (sub_le_self b pos.le))]
private theorem abs_le_of_measurable_lem_10 (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.abs_le_of_measurable_lem_4 h_measurable_hyp_40 g hg eg h hE b
  have absDef_478 := C.abs_le_of_measurable_lem_4 h_measurable_hyp_40 g hg eg h hE.compl b
  have parts := (ConvexMeasureNs2146.convex_measure_le_of_disjoint_lem_12 (C.measurable_eq_lem_244 hE).disjoint ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b)).trans
    (ConvexMeasureNs2062.convex_measure_le_lem_2072 inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← convex_measure_eq_lem_1800, C.convex_measure_eq_lem_5226 h_measurable_hyp_40 g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl absDef_478))))
end ConvexMeasureIndexNs2
theorem convex_measure_eq_of_measurable_lem_46 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.schemes_curves_eq_lem_2 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 f) (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.measurable_le_lem_60 (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := ConvexMeasureNs2146.measurable_eq_lem_150 le anti (ρ := z.schemes_curves_eq_lem_2)
    (fun a => by rw [hm a _ .univ, C.prop_fld_1436, inf_top_eq, convex_measure_eq_lem_1800]) (by rw [convex_measure_eq_lem_3834, C.sum_mem_lem_2074])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (convex_measure_eq_lem_4284 z fun a => ?_).symm, h_measurable_hyp_40, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, h_measurable_hyp_40 _ _ .univ, C.prop_fld_1436,
      top_inf_eq]
  obtain ⟨f', hf, coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  obtain ⟨g', hg, eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact coreArithmeticDef_570.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.abs_le_of_measurable_lem_14 f hf coreArithmeticDef_570]
  exact C.abs_le_of_measurable_lem_10 h_measurable_hyp_40 g hg eg h (artinGaloisDef_40 hf a) b
theorem convex_measure_eq_lem_1386 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g = z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 (f + g) ∧ ∀ a, C.ConvexMeasureShiftNs2 ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f).step a) :=
  ⟨by rw [(C.convex_measure_eq_lem_7482 g).convex_measure_eq_lem_1594 (fun a => (C.convex_measure_iff_lem_22 _).1 (h a) g) (C.convex_measure_eq_lem_966 g f), convex_measure_eq_lem_2026],
    C.convex_measure_prop_lem_1260 h f⟩
def IsTensorLiouvilleEqPred8 {L' : Type*} [CoreArithmeticExtendNs4 L'] (φ : BoundedLatticeHom L L') (core_arithmetic_eq_lem_15176 : ∀ a, val (φ a) = val a) : ConvexMeasureNs992 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  prop_fld_1436 := by rw [C.prop_fld_1436]; exact φ.map_top'
  measurable_eq_fld E F hE hF := by rw [C.measurable_eq_fld E F hE hF]; exact φ.map_inf' _ _
  measurable_eq_fld_2 E F hE hF := by rw [C.measurable_eq_fld_2 E F hE hF]; exact φ.map_sup' _ _
  measurable_eq_fld_4 E hE := by rw [core_arithmetic_eq_lem_15176, C.measurable_eq_fld_4 E hE]
def tensorLiouvilleDef_10 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : ConvexMeasureNs992 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  prop_fld_1436 := C.prop_fld_1436
  measurable_eq_fld E F hE hF := C.measurable_eq_fld _ _ (hπ hE) (hπ hF)
  measurable_eq_fld_2 E F hE hF := C.measurable_eq_fld_2 _ _ (hπ hE) (hπ hF)
  measurable_eq_fld_4 E hE := by rw [C.measurable_eq_fld_4 _ (hπ hE), map_measureReal_apply hπ hE]
end ConvexMeasureNs992

end PlacedTensorLiouville
