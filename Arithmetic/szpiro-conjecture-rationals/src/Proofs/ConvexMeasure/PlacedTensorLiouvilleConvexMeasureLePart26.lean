module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_2072 {a b : L} (h : a ≤ b) : val a ≤ val b := ConvexMeasureNs2062.strict.monotone h
theorem convex_measure_le_lem_4022 (a : L) : 0 ≤ val a := CoreArithmeticExtendNs4.val_bot (L := L) ▸ convex_measure_le_lem_2072 bot_le
theorem convex_measure_le_lem_156 (a : L) : val a ≤ mass_2 L := convex_measure_le_lem_2072 le_top

instance (x y : FilteredRingGrading L) : IsFiniteMeasure (complex_analytic_eq_lem_698 x y) := (core_arithmetic_mem_lem_374 x y).choose_spec.1
instance (x : FilteredRingGrading L) : IsFiniteMeasure x.schemes_curves_eq_lem_2 := by unfold schemes_curves_eq_lem_2; infer_instance
theorem tendsto_eq_lem_66 (x y : FilteredRingGrading L) (a b : ℝ) : (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (core_arithmetic_mem_lem_374 x y).choose_spec.2 a b

theorem tendsto_mono_eq_lem (y : FilteredRingGrading L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (mass_2 L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ConvexMeasureNs2062.up _ mono ⟨mass_2 L, by rintro _ ⟨n, rfl⟩; exact convex_measure_le_lem_156 _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_eq_lem_98 (S : L) (y : FilteredRingGrading L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - mass_2 L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_mono_eq_lem y).const_add (val S)).sub_const (mass_2 L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => convex_measure_le_lem_2072 inf_le_left
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S (y.step (-n))
  have := convex_measure_le_lem_156 (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem convex_measure_eq_lem_4226 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem convex_measure_eq_lem_4326 (x y : FilteredRingGrading L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : complex_analytic_eq_lem_698 x y = μ :=
  convex_measure_eq_lem_4226 fun a b => by rw [tendsto_eq_lem_66, h]

theorem measurable_tendsto_mono_eq_lem (x y : FilteredRingGrading L) : complex_analytic_eq_lem_698 y x = (complex_analytic_eq_lem_698 x y).map Prod.swap :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      tendsto_eq_lem_66, inf_comm]

private theorem tendsto_eq_of_measurable_mono_lem {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem convex_measure_eq_lem_3768 : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem convex_measure_eq_of_mono_lem_16 : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem convex_measure_eq_lem_1912 (x y : FilteredRingGrading L) (a : ℝ) : (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_eq_of_measurable_mono_lem (complex_analytic_eq_lem_698 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (convex_measure_eq_of_mono_lem_16 h)
  rw [← prod_iUnion, convex_measure_eq_lem_3768] at lim
  simp only [tendsto_eq_lem_66] at lim
  exact tendsto_nhds_unique lim (tendsto_eq_lem_98 _ y)

theorem measurable_eq_lem_130 (x y : FilteredRingGrading L) (b : ℝ) : (complex_analytic_eq_lem_698 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [measurable_tendsto_mono_eq_lem y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, convex_measure_eq_lem_1912]

private theorem convex_measure_eq_lem_5396 (x y : FilteredRingGrading L) (a : ℝ) : ((complex_analytic_eq_lem_698 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, convex_measure_eq_lem_1912]

theorem convex_measure_eq_lem_1800 (x : FilteredRingGrading L) (a : ℝ) : x.schemes_curves_eq_lem_2.real (Ici a) = val (x.step a) := convex_measure_eq_lem_5396 x x a

theorem convex_measure_eq_lem_3834 (x : FilteredRingGrading L) : x.schemes_curves_eq_lem_2.real univ = mass_2 L := by
  have lim := tendsto_eq_of_measurable_mono_lem x.schemes_curves_eq_lem_2 convex_measure_eq_of_mono_lem_16
  rw [convex_measure_eq_lem_3768] at lim
  simp only [convex_measure_eq_lem_1800] at lim
  exact tendsto_nhds_unique lim (tendsto_mono_eq_lem x)

theorem convex_measure_eq_lem_4284 (x : FilteredRingGrading L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.schemes_curves_eq_lem_2 = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [convex_measure_eq_lem_1800, h])

theorem convex_measure_eq_lem_5260 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).map Prod.fst = x.schemes_curves_eq_lem_2 := (convex_measure_eq_lem_4284 x (convex_measure_eq_lem_5396 x y)).symm

theorem convex_measure_eq_lem_2862 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).map Prod.snd = y.schemes_curves_eq_lem_2 := by
  rw [measurable_tendsto_mono_eq_lem y x, Measure.map_map measurable_snd measurable_swap]
  exact convex_measure_eq_lem_5260 y x

theorem measurable_eq_lem_174 (x y : FilteredRingGrading L) : (complex_analytic_eq_lem_698 x y).real univ = mass_2 L := by
  rw [← convex_measure_eq_lem_3834 x, ← convex_measure_eq_lem_5260 x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem integrable_integral_lt_lem_4 (x : FilteredRingGrading L) (a : ℝ) : x.schemes_curves_eq_lem_2.real (Iio a) = mass_2 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, convex_measure_eq_lem_3834, convex_measure_eq_lem_1800]

private theorem integral_lt_of_integrable_lem_2 {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem convex_measure_prop_of_measurable_integral_lem_2 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem measurable_prod_mem_lem (x : FilteredRingGrading L) : MemLp (fun a : ℝ => a) 2 x.schemes_curves_eq_lem_2 := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.schemes_curves_eq_lem_2 := by
    refine convex_measure_prop_of_measurable_integral_lem_2 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_lt_of_integrable_lem_2 x.integrable_eq_fld fun t ht => ?_)
    rw [← convex_measure_eq_lem_1800]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.schemes_curves_eq_lem_2 := by
    refine convex_measure_prop_of_measurable_integral_lem_2 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (mass_2 L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrable_eq_fld_6
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_lt_of_integrable_lem_2 int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← integrable_integral_lt_lem_4, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem convex_measure_eq_lem_2558 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (complex_analytic_eq_lem_698 x y) := by
  have := measurable_prod_mem_lem x
  rw [← convex_measure_eq_lem_5260 x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem convex_measure_eq_lem_464 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (complex_analytic_eq_lem_698 x y) := by
  have := measurable_prod_mem_lem y
  rw [← convex_measure_eq_lem_2862 x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end FilteredRingGrading

end PlacedTensorLiouville
