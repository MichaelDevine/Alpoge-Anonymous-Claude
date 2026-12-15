module

public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

variable {x x' : FilteredRingGrading L}

theorem convex_measure_iff_lem_306 : ConvexMeasureShiftNs x x' ↔ ∀ᵐ p ∂complex_analytic_eq_lem_698 x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (complex_analytic_eq_lem_698 x x') :=
    ((convex_measure_eq_lem_2558 x x').add (convex_measure_eq_lem_464 x x')).integrable_sq
  rw [ConvexMeasureShiftNs, ← convex_measure_iff_lem_82, ← pow_eq_zero_iff two_ne_zero, integral_eq_lem_364, convex_measure_eq_zero_lem_898,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem convex_measure_eq_lem_7440 (h : ConvexMeasureShiftNs x x') : complex_analytic_eq_lem_698 x x' = x.schemes_curves_eq_lem_2.map fun a => (a, -a) := by
  rw [← convex_measure_eq_lem_5260 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [convex_measure_iff_lem_306.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem convex_measure_eq_lem_7664 (h : ConvexMeasureShiftNs x x') : x'.schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map Neg.neg := by
  rw [← convex_measure_eq_lem_2862 x x', convex_measure_eq_lem_7440 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem convex_measure_eq_lem_1580 (h : ConvexMeasureShiftNs x x') : x'.integrable_integral_eq_of_tendsto_lem = -x.integrable_integral_eq_of_tendsto_lem := by
  rw [integrable_integral_eq_lem_28 x x', integral_eq_lem_418 x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [convex_measure_iff_lem_306.1 h] with p hp; linarith)

theorem convex_measure_le_lem_2230 (h : ConvexMeasureShiftNs x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.schemes_curves_eq_lem_2.real (Icc a b) := by
  rw [← tendsto_eq_lem_66, convex_measure_eq_lem_7440 h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem convex_measure_le_lem_4306 (h : ConvexMeasureShiftNs x x') (a : ℝ) : mass_2 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.schemes_curves_eq_lem_2.real (Iic a) := by
    rw [← convex_measure_eq_lem_1800, convex_measure_eq_lem_7664 h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [integrable_integral_lt_lem_4 x a, measureReal_mono (μ := x.schemes_curves_eq_lem_2) (Iio_subset_Iic_self (a := a))]

theorem convex_measure_eq_lem_5050 (h : ConvexMeasureShiftNs x x') {a b : ℝ} (hab : x.schemes_curves_eq_lem_2 (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [convex_measure_le_lem_2230 h, measureReal_def, hab]; simp)

private theorem convex_measure_eq_zero_lem_1052 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, CoreArithmeticExtendNs4.val_bot] using ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T

theorem convex_measure_eq_lem_2380 (h : ConvexMeasureShiftNs x x') {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := convex_measure_eq_lem_5050 h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ((convex_measure_le_lem_4306 h a).trans (convex_measure_eq_zero_lem_1052 hd).ge))

private def InjSurjStruct (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem convex_measure_prop_lem_458 (c : ℝ) : ConvexMeasureNs412 (InjSurjStruct c) where
  mono b d _ := by
    unfold InjSurjStruct
    split_ifs <;> linarith
  abelian_heights_le_lem_190 := ⟨1, fun b => by
    unfold InjSurjStruct
    split_ifs <;> simp
    positivity⟩

private theorem convex_measure_iff_lem_176 {c b : ℝ} : 1 ≤ InjSurjStruct c b ↔ c < b := by
  unfold InjSurjStruct
  split_ifs <;> simp [*]

private theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem convex_measure_lt_lem_62 (h : ConvexMeasureShiftNs x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := convex_measure_prop_lem_458 (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [abs_le_lem_2240, convex_measure_iff_lem_176]
  have key := convex_measure_eq_lem_5052 id _ convex_measure_eq_lem_3378 hl x x'
  rw [convex_measure_eq_lem_92, convex_measure_eq_lem_7440 h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.schemes_curves_eq_lem_2.real (Iio a) := by
    rw [← hT, ← measurable_eq_lem_130 x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [convex_measure_iff_lem_176]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← tendsto_eq_lem_66 x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.schemes_curves_eq_lem_2)
    ext
    simp [convex_measure_iff_lem_176]
  have hd := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 hinf.le
  refine IsCompl.of_eq hd (CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_)
  rw [convex_measure_eq_zero_lem_1052 hd, hT']
  linarith [integrable_integral_lt_lem_4 x a]

private theorem convex_measure_le_lem_2872 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂complex_analytic_eq_lem_698 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (complex_analytic_eq_lem_698 x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [tendsto_eq_lem_66, h.inf_eq_bot, CoreArithmeticExtendNs4.val_bot]
  have hu := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, convex_measure_eq_lem_1912, measurable_eq_lem_130] at hu
  have hc : (complex_analytic_eq_lem_698 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), measurable_eq_lem_174]
    linarith [h.sup_eq_top ▸ convex_measure_eq_zero_lem_1052 h.inf_eq_bot, show val (⊤ : L) = mass_2 L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem convex_measure_prop_lem_1336 {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : ConvexMeasureShiftNs x x' := by
  obtain ⟨t, h_le_hyp_3840, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [convex_measure_iff_lem_306]
  filter_upwards [ae_all_iff.2 fun a : t => convex_measure_le_lem_2872 (h a (h_le_hyp_3840 a.2))] with p hp
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem convex_measure_prop_lem_830 (h : ConvexMeasureShiftNs x x') (φ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hφ' : ConvexMeasureNs412 fun a => -φ (-a)) :
    ConvexMeasureShiftNs (comp φ hφ x) (comp _ hφ' x') := by
  have h_measurable_hyp_72 := hφ.mono.measurable
  have h_eq_hyp_1570 := hφ'.mono.measurable
  rw [convex_measure_iff_lem_306, convex_measure_eq_lem_5052,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [convex_measure_iff_lem_306.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem abs_eq_zero_lem_200 (x : FilteredRingGrading L) : ∀ᵐ a, x.schemes_curves_eq_lem_2 {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.schemes_curves_eq_lem_2 {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
