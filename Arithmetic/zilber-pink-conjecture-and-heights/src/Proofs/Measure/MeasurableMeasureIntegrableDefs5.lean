module

public import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureInnerProdFilterEq2
import Proofs.Measure.MeasurableMeasureFilter11
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableLe51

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
private theorem aux_eq_lem_12710 {a b : L} (h : a ≤ b) (aux_sym_6589 : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd aux_sym_6589 (not_le.2 (AuxStruct315.strict hl))

theorem aux_eq_lem_8136 : C.cell ∅ = ⊥ :=
  (aux_eq_lem_12710 bot_le (by rw [C.measurable_fld_7 _ .empty, measureReal_empty, aux_sym_7861.val_bot])).symm

private theorem le_of_measurable_lem_18 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.measurable_fld_2 E F hE hF, Set.inter_eq_left.2 h])

theorem aux_le_lem_9417 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.measurable_fld_2 E F hE hF]
  exact aux_eq_lem_12710 (C.le_of_measurable_lem_18 (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.measurable_fld_7 _ hE, C.measurable_fld_7 _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem eq_of_measurable_lem_14 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.aux_le_lem_9417 hE hF h.le) (C.aux_le_lem_9417 hF hE h.symm.le)

private theorem aux_sym_10508 : aux_sym_127 L = C.ν.real Set.univ := by
  rw [aux_sym_127, ← C.fld_1812, C.measurable_fld_7 _ MeasurableSet.univ]

private theorem of_measurable_lem_39 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.measurable_fld_2 E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.aux_eq_lem_8136]

theorem of_measurable_lem_54 {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.of_measurable_lem_39 hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.measurable_fld_5 _ _ hE hE.compl, Set.union_compl_self, C.fld_1812])⟩

private theorem measurable_lem_139 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem i_sup_i_union_eq_of_measurable_lem_3 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.measurable_fld_5 _ _ (measurable_lem_139 hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (aux_eq_lem_12710 (iSup_le fun n => C.le_of_measurable_lem_18 (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.measurable_fld_7 _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.measurable_fld_7 _ (measurable_lem_139 hE k)).symm.trans_le
    (AuxStruct315.strict.monotone (step k))

theorem i_inf_i_inter_eq_of_measurable_lem {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.measurable_fld_2 _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine aux_eq_lem_12710 (le_iInf fun n => C.le_of_measurable_lem_18 hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.measurable_fld_7 _ hI]
  exact ge_of_tendsto' t fun k => (AuxStruct315.strict.monotone (step k)).trans_eq (C.measurable_fld_7 _ (hD k))

private theorem aux_sym_217 {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrable_le_lem_4 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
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
  have aux_sym_3926 := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at aux_sym_3926
  refine (le_of_eq ?_).trans_lt aux_sym_3926
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem le_of_measurable_lem_11 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    AuxNs639 fun a => C.cell {ω | a ≤ g ω} := by
  have lv := aux_sym_217 hg
  refine ⟨fun a b hab => C.le_of_measurable_lem_18 (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.le_of_measurable_lem_18 (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.i_inf_i_inter_eq_of_measurable_lem fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.fld_1812,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.i_sup_i_union_eq_of_measurable_lem_3 fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.aux_eq_lem_8136,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.i_inf_i_inter_eq_of_measurable_lem fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrable_le_lem_4 hg h).congr_fun (fun a _ => by rw [C.measurable_fld_7 _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrable_le_lem_4 (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have aux_sym_6589 : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      AuxStruct315.strict.monotone (C.le_of_measurable_lem_18 (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub aux_sym_6589.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : aux_sym_127 L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.aux_sym_10508, C.measurable_fld_7 _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem aux_le_lem_8803 (f : Lp ℝ 2 C.ν) :
    AuxNs639 fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.le_of_measurable_lem_11 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def aux_sym_5807 (f : Lp ℝ 2 C.ν) : aux_sym_6440 L :=
  aux_sym_6440.aux_decl_157 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.aux_le_lem_8803 f)

theorem aux_le_lem_9408 (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.aux_sym_5807 f).step a = C.cell {ω | a ≤ g ω} :=
  C.eq_of_measurable_lem_14 (aux_sym_217 (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (aux_sym_217 hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem aux_lem_93 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem aux_eq_lem_12203 (f g : Lp ℝ 2 C.ν) : aux_decl_825 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', aux_sym_2110⟩ := C.aux_lem_93 f
  obtain ⟨g', hg', eg⟩ := C.aux_lem_93 g
  rw [Measure.map_congr (aux_sym_2110.prodMk eg)]
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.aux_le_lem_9408 f hf' aux_sym_2110, C.aux_le_lem_9408 g hg' eg, ← C.measurable_fld_2 _ _ (aux_sym_217 hf' a) (aux_sym_217 hg' b),
    C.measurable_fld_7 _ ((aux_sym_217 hf' a).inter (aux_sym_217 hg' b))]
  rfl

theorem aux_eq_lem_16101 (f : Lp ℝ 2 C.ν) : (C.aux_sym_5807 f).aux_decl_3 = C.ν.map f := by
  obtain ⟨f', hf', aux_sym_2110⟩ := C.aux_lem_93 f
  rw [Measure.map_congr aux_sym_2110]
  refine aux_eq_lem_9475 _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.aux_le_lem_9408 f hf' aux_sym_2110, C.measurable_fld_7 _ (aux_sym_217 hf' a)]
  rfl

theorem aux_lem_12941 : Isometry C.aux_sym_5807 := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', aux_sym_2110⟩ := C.aux_lem_93 f
  obtain ⟨g', hg', eg⟩ := C.aux_lem_93 g
  have h1 : dist (C.aux_sym_5807 f) (C.aux_sym_5807 g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [aux_sym_4449, aux_eq_lem_12203, Measure.map_congr (aux_sym_2110.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, aux_sym_2110, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem aux_sym_621 : C.aux_sym_5807 0 = 0 := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [C.aux_le_lem_9408 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, aux_sym_6440.aux_sym_8603]
  split_ifs with h <;> simp [h, C.fld_1812, C.aux_eq_lem_8136]

private theorem nnreal_eq_lem_49 (f g : Lp ℝ 2 C.ν) : C.aux_sym_5807 (f + g) = C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g ∧
    aux_sym_6129 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.aux_sym_5807 ((a : ℝ) • f) = a • C.aux_sym_5807 f :=
  aux_sym_10020.nnreal_eq_of_inner_prod_dist_lem (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.aux_lem_12941.dist_eq v w) C.aux_sym_621 trivial trivial

theorem aux_lem_8687 (f g : Lp ℝ 2 C.ν) : C.aux_sym_5807 (f + g) = C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g := (C.nnreal_eq_lem_49 f g).1

theorem eq_of_nnreal_lem_173 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.aux_sym_5807 ((c : ℝ) • f) = c • C.aux_sym_5807 f :=
  (C.nnreal_eq_lem_49 f f).2.2 c

theorem aux_sym_8375 (f g : Lp ℝ 2 C.ν) : aux_sym_6129 (C.aux_sym_5807 f) (C.aux_sym_5807 g) = inner ℝ f g := (C.nnreal_eq_lem_49 f g).2.1

theorem aux_lem_32421 (f : Lp ℝ 2 C.ν) : aux_sym_9799 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) := by
  change C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 (-f) = 0
  rw [← C.aux_lem_8687, add_neg_cancel, C.aux_sym_621]

def AuxNs6352 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem of_measurable_lem_43 {E : Set Ω} (hE : MeasurableSet E) : C.AuxNs6352 (C.cell E) := fun F hF => by
  rw [← C.measurable_fld_2 _ _ hE hF, ← C.measurable_fld_2 _ _ hE hF.compl,
    ← C.measurable_fld_5 _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem of_measurable_lem_15 {S : L} (h : C.AuxNs6352 S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have aux_sym_8653 : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.le_of_measurable_lem_18 hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.measurable_fld_2 _ _ hE.compl hU, aux_sym_8653]
  have m := AuxStruct315.aux_sym_4634 (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.of_measurable_lem_39 hE hF hd)).le)
  rw [hb, aux_sym_7861.val_bot] at m
  rw [e1]
  linarith

private theorem le_of_measurable_measure_lem_4 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem measurable_measure_le_lem {S : L} (h : C.AuxNs6352 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := measurable_measure_eq_lem C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => aux_sym_10201 _)
    (fun I hI => by rw [← C.measurable_fld_7 _ hI]; exact AuxStruct315.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.of_measurable_lem_15 h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => le_of_measurable_measure_lem_4 ?_, hμ⟩
  rw [hμ E hE, ← C.measurable_fld_7 _ hE]
  exact AuxStruct315.strict.monotone inf_le_right

theorem aux_iff_lem_110 (S : L) : C.AuxNs6352 S ↔ ∀ f, aux_sym_6440.AuxNs6352 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', aux_sym_2110⟩ := C.aux_lem_93 f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (aux_sym_2110.mono fun ω hω => by simp [hω])
    refine ((C.aux_lem_32421 f).aux_iff_lem_110 S).2 fun a ha => ?_
    have hE := aux_sym_217 hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.aux_eq_lem_16101, Measure.map_congr aux_sym_2110, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.eq_of_measurable_lem_14 (aux_sym_217 hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.aux_le_lem_9408 f hf' aux_sym_2110, C.aux_le_lem_9408 (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have aux_sym_2110 : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (aux_sym_2110.mono fun ω hω => by simp [hω])
    have k := ((C.aux_lem_32421 f).aux_iff_lem_110 S).1 (h f) (1 / 2) (by
      rw [C.aux_eq_lem_16101, Measure.map_congr aux_sym_2110, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.aux_le_lem_9408 f hm aux_sym_2110,
      C.aux_le_lem_9408 (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem aux_lem_4040 (f g : Lp ℝ 2 C.ν) : AuxNs5301 (C.aux_sym_5807 f) (C.aux_sym_5807 (-f)) (C.aux_sym_5807 g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.aux_lem_93 g
  rw [C.aux_le_lem_9408 g hg' eg]
  exact (C.aux_iff_lem_110 _).1 (C.of_measurable_lem_43 (aux_sym_217 hg' a)) f
private theorem aux_lem_23728 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.AuxNs6352 ((z ⊞₂ C.aux_sym_5807 f).step a) :=
  (C.aux_iff_lem_110 _).2 fun k =>
    (C.aux_lem_32421 k).aux_lem_29127 (fun b => (C.aux_iff_lem_110 _).1 (h b) k) (C.aux_lem_4040 k f) a

section AuxNs4045
variable {z : aux_sym_6440 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_step_14772 hg eg

private theorem aux_eq_lem_4796 : aux_decl_825 z (C.aux_sym_5807 g) = μ.map fun p => (p.2, g' p.1) := by
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, h_step_14772 _ _ (aux_sym_217 hg b), C.aux_le_lem_9408 g hg eg, inf_comm]

private theorem aux_eq_lem_11540 : (z ⊞₂ C.aux_sym_5807 g).aux_decl_3 = μ.map fun p => p.2 + g' p.1 := by
  rw [aux_eq_lem_15765 (fun a b => aux_le_lem_6193 z (C.aux_sym_5807 g) a b) (aux_eq_lem_2289 _ _).le,
    C.aux_eq_lem_4796 h_step_14772 g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem le_of_measurable_lem_2 (h : ∀ a, C.AuxNs6352 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step b) := by
  set w := z ⊞₂ C.aux_sym_5807 g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, h_step_30578, hm⟩ := C.measurable_measure_le_lem (C.aux_lem_23728 h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν h_step_30578
    have hs := AuxNs6650.le_of_measurable_measure_lem_3 (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' h_step_42058 hsg => by
        refine le_of_measurable_measure_lem_4 ?_
        rw [h_step_14772 _ _ h_step_42058, hm _ h_step_42058]
        refine AuxStruct315.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using aux_le_lem_6193 z (C.aux_sym_5807 g) (b' - s) s)) inf_le_left)
        rw [C.aux_le_lem_9408 g hg eg]; exact C.le_of_measurable_lem_18 h_step_42058 (aux_sym_217 hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := AuxStruct315.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact aux_sym_10201 _⟩
  have h_step_50523 : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (AuxStruct315.strict.monotone h_step_50523)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem le_of_measurable_lem_8 (h : ∀ a, C.AuxNs6352 (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.aux_sym_5807 g).step b) := by
  have l1 := C.le_of_measurable_lem_2 h_step_14772 g hg eg h hE b
  have aux_sym_1247 := C.le_of_measurable_lem_2 h_step_14772 g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.aux_sym_5807 g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← aux_eq_lem_3850,
      C.aux_eq_lem_11540 h_step_14772 g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.of_measurable_lem_15 (C.aux_lem_23728 h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.fld_1812, inf_top_eq] at split
  rw [inf_comm] at l1 aux_sym_1247 ⊢
  linarith
end AuxNs4045

theorem aux_lem_8981 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.aux_decl_3 ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, aux_decl_825 (C.aux_sym_5807 f) (z ⊞₂ C.aux_sym_5807 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m h_step_30578 hm using fun a => C.measurable_measure_le_lem (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (h_step_30578 a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => le_of_measurable_measure_lem_4 (by
    rw [hm b E hE, hm a E hE]; exact AuxStruct315.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.aux_decl_3.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.fld_1812, inf_top_eq, aux_eq_lem_3850]
  have hu : C.ν.real Set.univ = z.aux_decl_3.real Set.univ := by rw [aux_eq_lem_8542, C.aux_sym_10508]
  obtain ⟨μ, hfst, h_step_55462⟩ := AuxNs6650.measurable_measure_eq_lem_2 h_step_30578 anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have h_step_14772 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, h_step_55462 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.aux_decl_3 := by
    refine (aux_eq_lem_9475 z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      h_step_14772 _ _ MeasurableSet.univ, C.fld_1812, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, h_step_14772, fun f g => ?_⟩
  obtain ⟨f', hf', aux_sym_2110⟩ := C.aux_lem_93 f
  obtain ⟨g', hg', eg⟩ := C.aux_lem_93 g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift aux_sym_2110, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.aux_le_lem_9408 f hf' aux_sym_2110, ← C.le_of_measurable_lem_8 h_step_14772 g hg' eg h (aux_sym_217 hf' a) b]
  rfl

theorem aux_eq_lem_3038 {z : aux_sym_6440 L} (h : ∀ a, C.AuxNs6352 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.aux_sym_5807 f ⊞₂ C.aux_sym_5807 g = z ⊞₂ C.aux_sym_5807 (f + g) ∧ ∀ a, C.AuxNs6352 ((z ⊞₂ C.aux_sym_5807 f).step a) := by
  refine ⟨?_, C.aux_lem_23728 h f⟩
  rw [C.aux_lem_8687]
  exact (C.aux_lem_32421 g).aux_eq_lem_3409 (fun b => (C.aux_iff_lem_110 _).1 (h b) g) (C.aux_lem_4040 g f)

def aux_decl_402 {L' : Type*} [aux_sym_7861 L'] (φ : BoundedLatticeHom L L') (aux_sym_6589 : ∀ a, val (φ a) = val a) :
    AuxNs3234 Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  fld_1812 := by rw [C.fld_1812]; exact φ.map_top'
  measurable_fld_2 E F hE hF := by rw [C.measurable_fld_2 E F hE hF]; exact φ.map_inf' _ _
  measurable_fld_5 E F hE hF := by rw [C.measurable_fld_5 E F hE hF]; exact φ.map_sup' _ _
  measurable_fld_7 E hE := by simp only [aux_sym_6589, C.measurable_fld_7 E hE]
def aux_sym_254 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : AuxNs3234 Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  fld_1812 := by simp only [Set.preimage_univ, C.fld_1812]
  measurable_fld_2 E F hE hF := by rw [Set.preimage_inter]; exact C.measurable_fld_2 _ _ (hπ hE) (hπ hF)
  measurable_fld_5 E F hE hF := by rw [Set.preimage_union]; exact C.measurable_fld_5 _ _ (hπ hE) (hπ hF)
  measurable_fld_7 E hE := by rw [C.measurable_fld_7 _ (hπ hE), map_measureReal_apply hπ hE]
end AuxNs3234

end aux_sym_4249
