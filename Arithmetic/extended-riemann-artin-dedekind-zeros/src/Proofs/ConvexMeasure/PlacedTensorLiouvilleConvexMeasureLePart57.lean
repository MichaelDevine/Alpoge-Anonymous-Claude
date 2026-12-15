module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_2072 {a b : L} (h : a ≤ b) : val a ≤ val b := ConvexMeasureNs2062.convex_measure_le_lem_2072 h
theorem convex_measure_le_lem_4022 (a : L) : 0 ≤ val a := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 a
theorem convex_measure_le_lem_156 (a : L) : val a ≤ mass_2 L := CoreArithmeticExtendNs4.convex_measure_le_lem_156 a

instance (x y : FilteredRingGrading L) : IsFiniteMeasure (complex_analytic_eq_lem_698 x y) := (core_arithmetic_mem_lem_374 x y).choose_spec.1
instance (x : FilteredRingGrading L) : IsFiniteMeasure x.schemes_curves_eq_lem_2 := by unfold schemes_curves_eq_lem_2; infer_instance

theorem tendsto_eq_lem_66 (x y : FilteredRingGrading L) (a b : ℝ) :
    (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (core_arithmetic_mem_lem_374 x y).choose_spec.2 a b

private theorem convex_measure_eq_lem_3768 : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem convex_measure_eq_of_mono_lem_16 : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_mono_eq_lem (y : FilteredRingGrading L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (mass_2 L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => convex_measure_le_lem_2072 (hm k)) h

theorem tendsto_eq_lem_98 (S : L) (y : FilteredRingGrading L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendsto_mono_eq_lem y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (mass_2 L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => convex_measure_le_lem_2072 le_sup_right) (fun _ => convex_measure_le_lem_156 _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S (y.step (-n))]

theorem convex_measure_eq_lem_4226 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have h_mem_hyp_2074 : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, convex_measure_eq_lem_3768⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq h_mem_hyp_2074 h_mem_hyp_2074, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone convex_measure_eq_of_mono_lem_16 convex_measure_eq_of_mono_lem_16, convex_measure_eq_lem_3768, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem convex_measure_eq_lem_4326 (x y : FilteredRingGrading L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : complex_analytic_eq_lem_698 x y = μ :=
  convex_measure_eq_lem_4226 fun a b => (tendsto_eq_lem_66 x y a b).trans (h a b).symm

theorem measurable_tendsto_mono_eq_lem (x y : FilteredRingGrading L) : complex_analytic_eq_lem_698 y x = (complex_analytic_eq_lem_698 x y).map Prod.swap :=
  convex_measure_eq_lem_4326 y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, tendsto_eq_lem_66, inf_comm]

private theorem tendsto_eq_of_measurable_mono_lem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem convex_measure_eq_lem_1912 (x y : FilteredRingGrading L) (a : ℝ) :
    (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := tendsto_eq_of_measurable_mono_lem (complex_analytic_eq_lem_698 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (convex_measure_eq_of_mono_lem_16 k)
  rw [← prod_iUnion, convex_measure_eq_lem_3768] at h
  exact tendsto_nhds_unique h
    ((tendsto_eq_lem_98 (x.step a) y).congr fun _ => (tendsto_eq_lem_66 x y a _).symm)

theorem measurable_eq_lem_130 (x y : FilteredRingGrading L) (b : ℝ) :
    (complex_analytic_eq_lem_698 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [measurable_tendsto_mono_eq_lem y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, convex_measure_eq_lem_1912]

private theorem convex_measure_eq_lem_5396 (x y : FilteredRingGrading L) (a : ℝ) :
    ((complex_analytic_eq_lem_698 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, convex_measure_eq_lem_1912]

private theorem convex_measure_eq_lem_1648 (x y : FilteredRingGrading L) (b : ℝ) :
    ((complex_analytic_eq_lem_698 x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, measurable_eq_lem_130]

theorem convex_measure_eq_lem_1800 (x : FilteredRingGrading L) (a : ℝ) : x.schemes_curves_eq_lem_2.real (Ici a) = val (x.step a) := convex_measure_eq_lem_5396 x x a

theorem convex_measure_eq_lem_3834 (x : FilteredRingGrading L) : x.schemes_curves_eq_lem_2.real univ = mass_2 L := by
  have h := tendsto_eq_of_measurable_mono_lem x.schemes_curves_eq_lem_2 convex_measure_eq_of_mono_lem_16
  rw [convex_measure_eq_lem_3768] at h
  exact tendsto_nhds_unique h ((tendsto_mono_eq_lem x).congr fun _ => (convex_measure_eq_lem_1800 x _).symm)

theorem convex_measure_eq_lem_4284 (x : FilteredRingGrading L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.schemes_curves_eq_lem_2 = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, convex_measure_eq_lem_1800, h]

theorem convex_measure_eq_lem_5260 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).map Prod.fst = x.schemes_curves_eq_lem_2 :=
  (convex_measure_eq_lem_4284 x (convex_measure_eq_lem_5396 x y)).symm

theorem convex_measure_eq_lem_2862 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).map Prod.snd = y.schemes_curves_eq_lem_2 :=
  (convex_measure_eq_lem_4284 y (convex_measure_eq_lem_1648 x y)).symm

theorem measurable_eq_lem_174 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).real univ = mass_2 L := by
  rw [← convex_measure_eq_lem_3834 x, ← convex_measure_eq_lem_5260 x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem integrable_integral_lt_lem_4 (x : FilteredRingGrading L) (a : ℝ) : x.schemes_curves_eq_lem_2.real (Iio a) = mass_2 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, convex_measure_eq_lem_3834, convex_measure_eq_lem_1800]

private theorem integral_lt_of_integrable_lem_2 {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem convex_measure_prop_of_measurable_integral_lem_2 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem measurable_prod_mem_lem (x : FilteredRingGrading L) : MemLp (fun a : ℝ => a) 2 x.schemes_curves_eq_lem_2 := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.schemes_curves_eq_lem_2 := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine convex_measure_prop_of_measurable_integral_lem_2 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_lt_of_integrable_lem_2 x.integrable_eq_fld fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, convex_measure_eq_lem_1800]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.schemes_curves_eq_lem_2 := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine convex_measure_prop_of_measurable_integral_lem_2 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (mass_2 L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.integrable_eq_fld_6
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_lt_of_integrable_lem_2 hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, integrable_integral_lt_lem_4]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem convex_measure_eq_lem_2558 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_5260 x y ▸ measurable_prod_mem_lem x).comp_of_map measurable_fst.aemeasurable

theorem convex_measure_eq_lem_464 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2862 x y ▸ measurable_prod_mem_lem y).comp_of_map measurable_snd.aemeasurable

end FilteredRingGrading

end PlacedTensorLiouville
