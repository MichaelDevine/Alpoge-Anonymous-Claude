module

public import Proofs.Measure.MeasureIntegralFilterEq5

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_sym_5520 {a b : L} (h : a ≤ b) : val a ≤ val b := AuxStruct315.strict.monotone h
theorem aux_sym_10201 (a : L) : 0 ≤ val a := aux_sym_7861.val_bot (L := L) ▸ aux_sym_5520 bot_le
theorem aux_sym_630 (a : L) : val a ≤ aux_sym_127 L := aux_sym_5520 le_top

instance (x y : aux_sym_6440 L) : IsFiniteMeasure (aux_decl_825 x y) := (aux_lem_8969 x y).choose_spec.1
instance (x : aux_sym_6440 L) : IsFiniteMeasure x.aux_decl_3 := by unfold aux_decl_3; infer_instance
theorem aux_eq_lem_1601 (x y : aux_sym_6440 L) (a b : ℝ) : (aux_decl_825 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (aux_lem_8969 x y).choose_spec.2 a b

theorem tendsto_nhds_lem_126 (y : aux_sym_6440 L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (aux_sym_127 L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := AuxStruct315.up _ mono ⟨aux_sym_127 L, by rintro _ ⟨n, rfl⟩; exact aux_sym_630 _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_nhds_lem_57 (S : L) (y : aux_sym_6440 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - aux_sym_127 L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_nhds_lem_126 y).const_add (val S)).sub_const (aux_sym_127 L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => aux_sym_5520 inf_le_left
  have := AuxStruct315.aux_sym_4634 S (y.step (-n))
  have := aux_sym_630 (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem eq_of_measure_lem_8 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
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

theorem eq_of_measure_lem_10 (x y : aux_sym_6440 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : aux_decl_825 x y = μ :=
  eq_of_measure_lem_8 fun a b => by rw [aux_eq_lem_1601, h]

theorem aux_eq_lem_4314 (x y : aux_sym_6440 L) : aux_decl_825 y x = (aux_decl_825 x y).map Prod.swap :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      aux_eq_lem_1601, inf_comm]

private theorem tendsto_nhds_of_measurable_lem_4 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem i_union_eq_lem_9 : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem aux_mono_lem_86 : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem aux_eq_lem_4120 (x y : aux_sym_6440 L) (a : ℝ) : (aux_decl_825 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_nhds_of_measurable_lem_4 (aux_decl_825 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (aux_mono_lem_86 h)
  rw [← prod_iUnion, i_union_eq_lem_9] at lim
  simp only [aux_eq_lem_1601] at lim
  exact tendsto_nhds_unique lim (tendsto_nhds_lem_57 _ y)

theorem aux_eq_lem_8665 (x y : aux_sym_6440 L) (b : ℝ) : (aux_decl_825 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [aux_eq_lem_4314 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, aux_eq_lem_4120]

private theorem aux_eq_lem_11904 (x y : aux_sym_6440 L) (a : ℝ) : ((aux_decl_825 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, aux_eq_lem_4120]

theorem aux_eq_lem_3850 (x : aux_sym_6440 L) (a : ℝ) : x.aux_decl_3.real (Ici a) = val (x.step a) := aux_eq_lem_11904 x x a

theorem aux_eq_lem_8542 (x : aux_sym_6440 L) : x.aux_decl_3.real univ = aux_sym_127 L := by
  have lim := tendsto_nhds_of_measurable_lem_4 x.aux_decl_3 aux_mono_lem_86
  rw [i_union_eq_lem_9] at lim
  simp only [aux_eq_lem_3850] at lim
  exact tendsto_nhds_unique lim (tendsto_nhds_lem_126 x)

theorem aux_eq_lem_9475 (x : aux_sym_6440 L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.aux_decl_3 = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [aux_eq_lem_3850, h])

theorem aux_eq_lem_11641 (x y : aux_sym_6440 L) : (aux_decl_825 x y).map Prod.fst = x.aux_decl_3 := (aux_eq_lem_9475 x (aux_eq_lem_11904 x y)).symm

theorem aux_eq_lem_6242 (x y : aux_sym_6440 L) : (aux_decl_825 x y).map Prod.snd = y.aux_decl_3 := by
  rw [aux_eq_lem_4314 y x, Measure.map_map measurable_snd measurable_swap]
  exact aux_eq_lem_11641 y x

theorem aux_eq_lem_11026 (x y : aux_sym_6440 L) : (aux_decl_825 x y).real univ = aux_sym_127 L := by
  rw [← aux_eq_lem_8542 x, ← aux_eq_lem_11641 x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem aux_eq_lem_10225 (x : aux_sym_6440 L) (a : ℝ) : x.aux_decl_3.real (Iio a) = aux_sym_127 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, aux_eq_lem_8542, aux_eq_lem_3850]

private theorem integral_ennreal_lt_of_measure_lem {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem of_measurable_measure_lem_6 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem aux_lem_10232 (x : aux_sym_6440 L) : MemLp (fun a : ℝ => a) 2 x.aux_decl_3 := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.aux_decl_3 := by
    refine of_measurable_measure_lem_6 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ennreal_lt_of_measure_lem x.integrable_fld fun t ht => ?_)
    rw [← aux_eq_lem_3850]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.aux_decl_3 := by
    refine of_measurable_measure_lem_6 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (aux_sym_127 L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrable_fld_2
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ennreal_lt_of_measure_lem int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← aux_eq_lem_10225, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem aux_lem_11108 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (aux_decl_825 x y) := by
  have := aux_lem_10232 x
  rw [← aux_eq_lem_11641 x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem aux_lem_1879 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (aux_decl_825 x y) := by
  have := aux_lem_10232 y
  rw [← aux_eq_lem_6242 x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end aux_sym_6440

end aux_sym_4249
