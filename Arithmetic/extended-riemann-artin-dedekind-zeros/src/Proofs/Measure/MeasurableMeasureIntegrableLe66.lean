module

public import Proofs.Measure.MeasureIntegralFilterEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_sym_5520 {a b : L} (h : a ≤ b) : val a ≤ val b := AuxStruct315.aux_sym_5520 h
theorem aux_sym_10201 (a : L) : 0 ≤ val a := aux_sym_7861.aux_sym_10201 a
theorem aux_sym_630 (a : L) : val a ≤ aux_sym_127 L := aux_sym_7861.aux_sym_630 a

instance (x y : aux_sym_6440 L) : IsFiniteMeasure (aux_decl_825 x y) := (aux_lem_8969 x y).choose_spec.1
instance (x : aux_sym_6440 L) : IsFiniteMeasure x.aux_decl_3 := by unfold aux_decl_3; infer_instance

theorem aux_eq_lem_1601 (x y : aux_sym_6440 L) (a b : ℝ) :
    (aux_decl_825 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (aux_lem_8969 x y).choose_spec.2 a b

private theorem i_union_eq_lem_9 : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem aux_mono_lem_86 : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_nhds_lem_126 (y : aux_sym_6440 L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (aux_sym_127 L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ aux_sym_7861.i_sup_lem_6 hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => aux_sym_5520 (hm k)) h

theorem tendsto_nhds_lem_57 (S : L) (y : aux_sym_6440 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendsto_nhds_lem_126 y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (aux_sym_127 L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => aux_sym_5520 le_sup_right) (fun _ => aux_sym_630 _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [AuxStruct315.aux_sym_4634 S (y.step (-n))]

theorem eq_of_measure_lem_8 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have h_step_26873 : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, i_union_eq_lem_9⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq h_step_26873 h_step_26873, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone aux_mono_lem_86 aux_mono_lem_86, i_union_eq_lem_9, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem eq_of_measure_lem_10 (x y : aux_sym_6440 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : aux_decl_825 x y = μ :=
  eq_of_measure_lem_8 fun a b => (aux_eq_lem_1601 x y a b).trans (h a b).symm

theorem aux_eq_lem_4314 (x y : aux_sym_6440 L) : aux_decl_825 y x = (aux_decl_825 x y).map Prod.swap :=
  eq_of_measure_lem_10 y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, aux_eq_lem_1601, inf_comm]

private theorem tendsto_nhds_of_measurable_lem_4 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem aux_eq_lem_4120 (x y : aux_sym_6440 L) (a : ℝ) :
    (aux_decl_825 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := tendsto_nhds_of_measurable_lem_4 (aux_decl_825 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (aux_mono_lem_86 k)
  rw [← prod_iUnion, i_union_eq_lem_9] at h
  exact tendsto_nhds_unique h
    ((tendsto_nhds_lem_57 (x.step a) y).congr fun _ => (aux_eq_lem_1601 x y a _).symm)

theorem aux_eq_lem_8665 (x y : aux_sym_6440 L) (b : ℝ) :
    (aux_decl_825 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [aux_eq_lem_4314 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, aux_eq_lem_4120]

private theorem aux_eq_lem_11904 (x y : aux_sym_6440 L) (a : ℝ) :
    ((aux_decl_825 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, aux_eq_lem_4120]

private theorem aux_eq_lem_3484 (x y : aux_sym_6440 L) (b : ℝ) :
    ((aux_decl_825 x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, aux_eq_lem_8665]

theorem aux_eq_lem_3850 (x : aux_sym_6440 L) (a : ℝ) : x.aux_decl_3.real (Ici a) = val (x.step a) := aux_eq_lem_11904 x x a

theorem aux_eq_lem_8542 (x : aux_sym_6440 L) : x.aux_decl_3.real univ = aux_sym_127 L := by
  have h := tendsto_nhds_of_measurable_lem_4 x.aux_decl_3 aux_mono_lem_86
  rw [i_union_eq_lem_9] at h
  exact tendsto_nhds_unique h ((tendsto_nhds_lem_126 x).congr fun _ => (aux_eq_lem_3850 x _).symm)

theorem aux_eq_lem_9475 (x : aux_sym_6440 L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.aux_decl_3 = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, aux_eq_lem_3850, h]

theorem aux_eq_lem_11641 (x y : aux_sym_6440 L) : (aux_decl_825 x y).map Prod.fst = x.aux_decl_3 :=
  (aux_eq_lem_9475 x (aux_eq_lem_11904 x y)).symm

theorem aux_eq_lem_6242 (x y : aux_sym_6440 L) : (aux_decl_825 x y).map Prod.snd = y.aux_decl_3 :=
  (aux_eq_lem_9475 y (aux_eq_lem_3484 x y)).symm

theorem aux_eq_lem_11026 (x y : aux_sym_6440 L) : (aux_decl_825 x y).real univ = aux_sym_127 L := by
  rw [← aux_eq_lem_8542 x, ← aux_eq_lem_11641 x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem aux_eq_lem_10225 (x : aux_sym_6440 L) (a : ℝ) : x.aux_decl_3.real (Iio a) = aux_sym_127 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, aux_eq_lem_8542, aux_eq_lem_3850]

private theorem integral_ennreal_lt_of_measure_lem {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem of_measurable_measure_lem_6 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem aux_lem_10232 (x : aux_sym_6440 L) : MemLp (fun a : ℝ => a) 2 x.aux_decl_3 := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.aux_decl_3 := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine of_measurable_measure_lem_6 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ennreal_lt_of_measure_lem x.integrable_fld fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, aux_eq_lem_3850]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.aux_decl_3 := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine of_measurable_measure_lem_6 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (aux_sym_127 L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.integrable_fld_2
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ennreal_lt_of_measure_lem hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, aux_eq_lem_10225]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem aux_lem_11108 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (aux_decl_825 x y) :=
  (aux_eq_lem_11641 x y ▸ aux_lem_10232 x).comp_of_map measurable_fst.aemeasurable

theorem aux_lem_1879 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (aux_decl_825 x y) :=
  (aux_eq_lem_6242 x y ▸ aux_lem_10232 y).comp_of_map measurable_snd.aemeasurable

end aux_sym_6440

end aux_sym_4249
