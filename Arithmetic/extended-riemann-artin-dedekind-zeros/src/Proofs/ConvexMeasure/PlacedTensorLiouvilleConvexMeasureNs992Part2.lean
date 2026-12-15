module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart65
import Proofs.ConvexMeasure.ConvexMeasureNs2146LevelTopPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableExpAbsPart2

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
private theorem convex_measure_eq_lem_5802 {a b : L} (h : a ≤ b) (core_arithmetic_eq_lem_15176 : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd core_arithmetic_eq_lem_15176 (not_le.2 (ConvexMeasureNs2062.strict hl))

theorem measurable_le_lem_26 : C.cell ∅ = ⊥ :=
  (convex_measure_eq_lem_5802 bot_le (by rw [C.measurable_eq_fld_4 _ .empty, measureReal_empty, CoreArithmeticExtendNs4.val_bot])).symm

private theorem convex_measure_le_of_measurable_lem_56 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.measurable_eq_fld E F hE hF, Set.inter_eq_left.2 h])

theorem convex_measure_le_of_measurable_lem_48 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.measurable_eq_fld E F hE hF]
  exact convex_measure_eq_lem_5802 (C.convex_measure_le_of_measurable_lem_56 (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.measurable_eq_fld_4 _ hE, C.measurable_eq_fld_4 _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem convex_measure_eq_of_measurable_lem_92 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.convex_measure_le_of_measurable_lem_48 hE hF h.le) (C.convex_measure_le_of_measurable_lem_48 hF hE h.symm.le)

private theorem sum_mem_lem_2074 : mass_2 L = C.ν.real Set.univ := by
  rw [mass_2, ← C.prop_fld_1436, C.measurable_eq_fld_4 _ MeasurableSet.univ]

private theorem disjoint_prop_of_measurable_lem {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.measurable_eq_fld E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.measurable_le_lem_26]

theorem measurable_eq_lem_244 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjoint_prop_of_measurable_lem hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.measurable_eq_fld_2 _ _ hE hE.compl, Set.union_compl_self, C.prop_fld_1436])⟩

private theorem measurable_prop_lem_64 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem measurable_eq_lem_168 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.measurable_eq_fld_2 _ _ (measurable_prop_lem_64 hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (convex_measure_eq_lem_5802 (iSup_le fun n => C.convex_measure_le_of_measurable_lem_56 (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.measurable_eq_fld_4 _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.measurable_eq_fld_4 _ (measurable_prop_lem_64 hE k)).symm.trans_le
    (ConvexMeasureNs2062.strict.monotone (step k))

theorem measurable_eq_lem_28 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.measurable_eq_fld _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine convex_measure_eq_lem_5802 (le_iInf fun n => C.convex_measure_le_of_measurable_lem_56 hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.measurable_eq_fld_4 _ hI]
  exact ge_of_tendsto' t fun k => (ConvexMeasureNs2062.strict.monotone (step k)).trans_eq (C.measurable_eq_fld_4 _ (hD k))

private theorem artinGaloisDef_40 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrable_abs_le_lem {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have core_arithmetic_le_lem_2380 := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at core_arithmetic_le_lem_2380
  refine (le_of_eq ?_).trans_lt core_arithmetic_le_lem_2380
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem abs_le_of_measurable_lem_12 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    ConvexMeasureRingNs fun a => C.cell {ω | a ≤ g ω} := by
  have lv := artinGaloisDef_40 hg
  refine ⟨fun a b hab => C.convex_measure_le_of_measurable_lem_56 (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.convex_measure_le_of_measurable_lem_56 (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.measurable_eq_lem_28 fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.prop_fld_1436,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.measurable_eq_lem_168 fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.measurable_le_lem_26,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.measurable_eq_lem_28 fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrable_abs_le_lem hg h).congr_fun (fun a _ => by rw [C.measurable_eq_fld_4 _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrable_abs_le_lem (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have core_arithmetic_eq_lem_15176 : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      ConvexMeasureNs2062.strict.monotone (C.convex_measure_le_of_measurable_lem_56 (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub core_arithmetic_eq_lem_15176.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : mass_2 L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.sum_mem_lem_2074, C.measurable_eq_fld_4 _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem measurable_abs_le_lem_36 (f : Lp ℝ 2 C.ν) :
    ConvexMeasureRingNs fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.abs_le_of_measurable_lem_12 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def core_arithmetic_eq_of_matrix_lem_476 (f : Lp ℝ 2 C.ν) : FilteredRingGrading L :=
  FilteredRingGrading.convexMeasureDef_16 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.measurable_abs_le_lem_36 f)

theorem abs_le_of_measurable_lem_14 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.core_arithmetic_eq_of_matrix_lem_476 f).step a = C.cell {ω | a ≤ g ω} :=
  C.convex_measure_eq_of_measurable_lem_92 (artinGaloisDef_40 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (artinGaloisDef_40 hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem core_arithmetic_exists_of_abs_lem (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem convex_measure_eq_lem_5562 (f g : Lp ℝ 2 C.ν) : complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  obtain ⟨g', hg', eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  rw [Measure.map_congr (coreArithmeticDef_570.prodMk eg)]
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.abs_le_of_measurable_lem_14 f hf' coreArithmeticDef_570, C.abs_le_of_measurable_lem_14 g hg' eg, ← C.measurable_eq_fld _ _ (artinGaloisDef_40 hf' a) (artinGaloisDef_40 hg' b),
    C.measurable_eq_fld_4 _ ((artinGaloisDef_40 hf' a).inter (artinGaloisDef_40 hg' b))]
  rfl

theorem measurable_eq_lem_242 (f : Lp ℝ 2 C.ν) : (C.core_arithmetic_eq_of_matrix_lem_476 f).schemes_curves_eq_lem_2 = C.ν.map f := by
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  rw [Measure.map_congr coreArithmeticDef_570]
  refine convex_measure_eq_lem_4284 _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.abs_le_of_measurable_lem_14 f hf' coreArithmeticDef_570, C.measurable_eq_fld_4 _ (artinGaloisDef_40 hf' a)]
  rfl

theorem convex_measure_eq_zero_lem_458 : Isometry C.core_arithmetic_eq_of_matrix_lem_476 := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  obtain ⟨g', hg', eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  have h1 : dist (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [integral_eq_lem_174, convex_measure_eq_lem_5562, Measure.map_congr (coreArithmeticDef_570.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, coreArithmeticDef_570, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem convex_measure_eq_zero_lem_44 : C.core_arithmetic_eq_of_matrix_lem_476 0 = 0 := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [C.abs_le_of_measurable_lem_14 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with h <;> simp [h, C.prop_fld_1436, C.measurable_le_lem_26]

private theorem convex_measure_eq_lem_3682 (f g : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 (f + g) = C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g ∧
    tensorLiouvilleDef_126 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.core_arithmetic_eq_of_matrix_lem_476 ((a : ℝ) • f) = a • C.core_arithmetic_eq_of_matrix_lem_476 f :=
  CoreArithmeticNs3666.convex_measure_eq_lem_2752 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.convex_measure_eq_zero_lem_458.dist_eq v w) C.convex_measure_eq_zero_lem_44 trivial trivial

theorem convex_measure_eq_lem_2026 (f g : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 (f + g) = C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g := (C.convex_measure_eq_lem_3682 f g).1

theorem convex_measure_eq_lem_2470 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.core_arithmetic_eq_of_matrix_lem_476 ((c : ℝ) • f) = c • C.core_arithmetic_eq_of_matrix_lem_476 f :=
  (C.convex_measure_eq_lem_3682 f f).2.2 c

theorem convex_measure_eq_lem_5704 (f g : Lp ℝ 2 C.ν) : tensorLiouvilleDef_126 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 g) = inner ℝ f g := (C.convex_measure_eq_lem_3682 f g).2.1

theorem convex_measure_eq_lem_7482 (f : Lp ℝ 2 C.ν) : ConvexMeasureShiftNs (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) := by
  change C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 (-f) = 0
  rw [← C.convex_measure_eq_lem_2026, add_neg_cancel, C.convex_measure_eq_zero_lem_44]

def ConvexMeasureShiftNs2 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem measurable_iff_lem_8 {E : Set Ω} (hE : MeasurableSet E) : C.ConvexMeasureShiftNs2 (C.cell E) := fun F hF => by
  rw [← C.measurable_eq_fld _ _ hE hF, ← C.measurable_eq_fld _ _ hE hF.compl,
    ← C.measurable_eq_fld_2 _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem convex_measure_le_of_measurable_disjoint_lem {S : L} (h : C.ConvexMeasureShiftNs2 S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have IsArtinGaloisLtPred82 : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.convex_measure_le_of_measurable_lem_56 hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.measurable_eq_fld _ _ hE.compl hU, IsArtinGaloisLtPred82]
  have m := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.disjoint_prop_of_measurable_lem hE hF hd)).le)
  rw [hb, CoreArithmeticExtendNs4.val_bot] at m
  rw [e1]
  linarith

private theorem convex_measure_le_of_measurable_lem_10 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem measurable_le_lem_60 {S : L} (h : C.ConvexMeasureShiftNs2 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := measurable_eq_of_disjoint_lem C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => convex_measure_le_lem_4022 _)
    (fun I hI => by rw [← C.measurable_eq_fld_4 _ hI]; exact ConvexMeasureNs2062.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.convex_measure_le_of_measurable_disjoint_lem h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => convex_measure_le_of_measurable_lem_10 ?_, hμ⟩
  rw [hμ E hE, ← C.measurable_eq_fld_4 _ hE]
  exact ConvexMeasureNs2062.strict.monotone inf_le_right

theorem convex_measure_iff_lem_22 (S : L) : C.ConvexMeasureShiftNs2 S ↔ ∀ f, FilteredRingGrading.ConvexMeasureShiftNs2 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (coreArithmeticDef_570.mono fun ω hω => by simp [hω])
    refine ((C.convex_measure_eq_lem_7482 f).convex_measure_iff_lem_22 S).2 fun a ha => ?_
    have hE := artinGaloisDef_40 hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.measurable_eq_lem_242, Measure.map_congr coreArithmeticDef_570, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.convex_measure_eq_of_measurable_lem_92 (artinGaloisDef_40 hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.abs_le_of_measurable_lem_14 f hf' coreArithmeticDef_570, C.abs_le_of_measurable_lem_14 (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have coreArithmeticDef_570 : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (coreArithmeticDef_570.mono fun ω hω => by simp [hω])
    have k := ((C.convex_measure_eq_lem_7482 f).convex_measure_iff_lem_22 S).1 (h f) (1 / 2) (by
      rw [C.measurable_eq_lem_242, Measure.map_congr coreArithmeticDef_570, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.abs_le_of_measurable_lem_14 f hm coreArithmeticDef_570,
      C.abs_le_of_measurable_lem_14 (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem convex_measure_eq_lem_966 (f g : Lp ℝ 2 C.ν) : WittSubspacePointsNs4 (C.core_arithmetic_eq_of_matrix_lem_476 f) (C.core_arithmetic_eq_of_matrix_lem_476 (-f)) (C.core_arithmetic_eq_of_matrix_lem_476 g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  rw [C.abs_le_of_measurable_lem_14 g hg' eg]
  exact (C.convex_measure_iff_lem_22 _).1 (C.measurable_iff_lem_8 (artinGaloisDef_40 hg' a)) f
private theorem convex_measure_prop_lem_1260 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.ConvexMeasureShiftNs2 ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f).step a) :=
  (C.convex_measure_iff_lem_22 _).2 fun k =>
    (C.convex_measure_eq_lem_7482 k).convex_measure_eq_lem_6714 (fun b => (C.convex_measure_iff_lem_22 _).1 (h b) k) (C.convex_measure_eq_lem_966 k f) a

section ConvexMeasureIndexNs2
variable {z : FilteredRingGrading L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_hyp_40 hg eg

private theorem abs_le_lem_656 : complex_analytic_eq_lem_698 z (C.core_arithmetic_eq_of_matrix_lem_476 g) = μ.map fun p => (p.2, g' p.1) := by
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, h_measurable_hyp_40 _ _ (artinGaloisDef_40 hg b), C.abs_le_of_measurable_lem_14 g hg eg, inf_comm]

private theorem convex_measure_eq_lem_5226 : (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).schemes_curves_eq_lem_2 = μ.map fun p => p.2 + g' p.1 := by
  rw [convex_measure_eq_lem_7298 (fun a b => convex_measure_le_lem_2472 z (C.core_arithmetic_eq_of_matrix_lem_476 g) a b) (convex_measure_eq_lem_1062 _ _).le,
    C.abs_le_lem_656 h_measurable_hyp_40 g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem abs_le_of_measurable_lem_4 (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b) := by
  set w := z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, h_step_hyp_34698, hm⟩ := C.measurable_le_lem_60 (C.convex_measure_prop_lem_1260 h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν h_step_hyp_34698
    have hs := ConvexMeasureNs2146.abs_le_of_measurable_lem_2 (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' h_exp_le_hyp_114 hsg => by
        refine convex_measure_le_of_measurable_lem_10 ?_
        rw [h_measurable_hyp_40 _ _ h_exp_le_hyp_114, hm _ h_exp_le_hyp_114]
        refine ConvexMeasureNs2062.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using convex_measure_le_lem_2472 z (C.core_arithmetic_eq_of_matrix_lem_476 g) (b' - s) s)) inf_le_left)
        rw [C.abs_le_of_measurable_lem_14 g hg eg]; exact C.convex_measure_le_of_measurable_lem_56 h_exp_le_hyp_114 (artinGaloisDef_40 hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := ConvexMeasureNs2062.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact convex_measure_le_lem_4022 _⟩
  have h_eq_hyp_8844 : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (ConvexMeasureNs2062.strict.monotone h_eq_hyp_8844)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem abs_le_of_measurable_lem_10 (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b) := by
  have l1 := C.abs_le_of_measurable_lem_4 h_measurable_hyp_40 g hg eg h hE b
  have sqrtNormIntegralDef := C.abs_le_of_measurable_lem_4 h_measurable_hyp_40 g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← convex_measure_eq_lem_1800,
      C.convex_measure_eq_lem_5226 h_measurable_hyp_40 g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.convex_measure_le_of_measurable_disjoint_lem (C.convex_measure_prop_lem_1260 h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.prop_fld_1436, inf_top_eq] at split
  rw [inf_comm] at l1 sqrtNormIntegralDef ⊢
  linarith
end ConvexMeasureIndexNs2

theorem convex_measure_eq_of_measurable_lem_46 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.schemes_curves_eq_lem_2 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 f) (z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m h_step_hyp_34698 hm using fun a => C.measurable_le_lem_60 (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (h_step_hyp_34698 a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => convex_measure_le_of_measurable_lem_10 (by
    rw [hm b E hE, hm a E hE]; exact ConvexMeasureNs2062.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.schemes_curves_eq_lem_2.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.prop_fld_1436, inf_top_eq, convex_measure_eq_lem_1800]
  have hu : C.ν.real Set.univ = z.schemes_curves_eq_lem_2.real Set.univ := by rw [convex_measure_eq_lem_3834, C.sum_mem_lem_2074]
  obtain ⟨μ, hfst, h_step_hyp_62646⟩ := ConvexMeasureNs2146.measurable_eq_lem_150 h_step_hyp_34698 anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, h_step_hyp_62646 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.schemes_curves_eq_lem_2 := by
    refine (convex_measure_eq_lem_4284 z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      h_measurable_hyp_40 _ _ MeasurableSet.univ, C.prop_fld_1436, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, h_measurable_hyp_40, fun f g => ?_⟩
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := C.core_arithmetic_exists_of_abs_lem f
  obtain ⟨g', hg', eg⟩ := C.core_arithmetic_exists_of_abs_lem g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift coreArithmeticDef_570, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.abs_le_of_measurable_lem_14 f hf' coreArithmeticDef_570, ← C.abs_le_of_measurable_lem_10 h_measurable_hyp_40 g hg' eg h (artinGaloisDef_40 hf' a) b]
  rfl

theorem convex_measure_eq_lem_1386 {z : FilteredRingGrading L} (h : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g = z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 (f + g) ∧ ∀ a, C.ConvexMeasureShiftNs2 ((z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 f).step a) := by
  refine ⟨?_, C.convex_measure_prop_lem_1260 h f⟩
  rw [C.convex_measure_eq_lem_2026]
  exact (C.convex_measure_eq_lem_7482 g).convex_measure_eq_lem_1594 (fun b => (C.convex_measure_iff_lem_22 _).1 (h b) g) (C.convex_measure_eq_lem_966 g f)

def IsTensorLiouvilleEqPred8 {L' : Type*} [CoreArithmeticExtendNs4 L'] (φ : BoundedLatticeHom L L') (core_arithmetic_eq_lem_15176 : ∀ a, val (φ a) = val a) :
    ConvexMeasureNs992 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  prop_fld_1436 := by rw [C.prop_fld_1436]; exact φ.map_top'
  measurable_eq_fld E F hE hF := by rw [C.measurable_eq_fld E F hE hF]; exact φ.map_inf' _ _
  measurable_eq_fld_2 E F hE hF := by rw [C.measurable_eq_fld_2 E F hE hF]; exact φ.map_sup' _ _
  measurable_eq_fld_4 E hE := by simp only [core_arithmetic_eq_lem_15176, C.measurable_eq_fld_4 E hE]
def tensorLiouvilleDef_10 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : ConvexMeasureNs992 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  prop_fld_1436 := by simp only [Set.preimage_univ, C.prop_fld_1436]
  measurable_eq_fld E F hE hF := by rw [Set.preimage_inter]; exact C.measurable_eq_fld _ _ (hπ hE) (hπ hF)
  measurable_eq_fld_2 E F hE hF := by rw [Set.preimage_union]; exact C.measurable_eq_fld_2 _ _ (hπ hE) (hπ hF)
  measurable_eq_fld_4 E hE := by rw [C.measurable_eq_fld_4 _ (hπ hE), map_measureReal_apply hπ hE]
end ConvexMeasureNs992

end PlacedTensorLiouville
