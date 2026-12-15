module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x x' n n' y : FilteredRingGrading L} {S T : L}

private theorem convex_measure_eq_lem_1384 (a b : L) : convexMeasureDef_34 a b = rel a b + rel b a := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs2062.rel, inf_comm b a]; linarith

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_1792 (hx : ConvexMeasureShiftNs x x') (hn : ConvexMeasureShiftNs n n') (h : WittSubspacePointsNs4 n n' x) (h' : WittSubspacePointsNs4 n n' x') :
    WittSubspacePointsNs4 x x' n ∧ WittSubspacePointsNs4 x x' n' := by
  constructor <;> refine (hx.polynomial_rings_iff_lem_330 _).2 ?_ <;> linarith [(hn.polynomial_rings_iff_lem_330 x).1 h,
    (hn.polynomial_rings_iff_lem_330 x').1 h', hx.convex_measure_iff_lem_230 n, hx.convex_measure_iff_lem_230 n', convex_measure_eq_lem_500 x n, convex_measure_eq_lem_500 x n', convex_measure_eq_lem_500 x' n,
    convex_measure_eq_lem_500 x' n']

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_1740 (h : ConvexMeasureShiftNs x x') (hS : ConvexMeasureShiftNs2 x x' S) (hT : ConvexMeasureShiftNs2 x x' T) :
    ConvexMeasureShiftNs2 x x' (S ⊔ T) ∧ ConvexMeasureShiftNs2 x x' (S ⊓ T) :=
  ⟨h.abs_subset_lem_22.2.2.1 hS hT, h.abs_subset_lem_22.2.2.2.1 hS hT⟩

theorem convex_measure_eq_zero_lem_850 (x x' : FilteredRingGrading L) : ConvexMeasureShiftNs2 x x' ⊥ := by
  simp [ConvexMeasureShiftNs2, convex_measure_eq_zero_lem_478]

theorem ConvexMeasureShiftNs.convex_measure_eq_zero_lem_692 (h : ConvexMeasureShiftNs x x') : x.integrable_integral_eq_of_tendsto_lem + x'.integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [h.integrable_integral_eq_of_tendsto_lem]; ring

theorem ConvexMeasureShiftNs.convex_measure_mem_lem_476 (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs2 x x' ⊤ := h.abs_subset_lem_22.2.1

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_810 (h : ConvexMeasureShiftNs x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, ConvexMeasureShiftNs2 x x' (A j)) : ConvexMeasureShiftNs2 x x' (s.sup A) :=
  Finset.sup_induction (convex_measure_eq_zero_lem_850 x x')
    (fun _ ha _ hb => h.abs_subset_lem_22.2.2.1 ha hb) hA

theorem ConvexMeasureShiftNs2.smul (h : ConvexMeasureShiftNs2 x x' S) (c : ℝ≥0) : ConvexMeasureShiftNs2 (c • x) (c • x') S := by
  simp_all [ConvexMeasureShiftNs2, convex_measure_eq_lem_5064, ← mul_add]

theorem ConvexMeasureShiftNs.convex_measure_lt_lem_90 (h : ConvexMeasureShiftNs x x') (h' : ConvexMeasureShiftNs x y) (hy : WittSubspacePointsNs4 x x' y) : y = x' :=
  h.witt_subspace_prop_lem_2 hy h.convex_measure_eq_lem_1652
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_2732 (h : ConvexMeasureShiftNs x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.convex_measure_mem_lem_280 a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem abs_eq_lem_1090 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.integrable_integral_eq_of_tendsto_lem + x'.integrable_integral_eq_of_tendsto_lem) : ConvexMeasureShiftNs x x' := by
  refine convex_measure_eq_lem_494 (fun a b => ?_) (by rwa [convex_measure_eq_zero_lem_854])
  rw [convex_measure_ne_zero_lem_168]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_126 (h : ConvexMeasureShiftNs x x') (c : ℝ) : ConvexMeasureShiftNs (x.convex_measure_eq_lem_126 c) (x'.convex_measure_eq_lem_126 (-c)) := by
  refine abs_eq_lem_1090 (fun a b hab => ?_) ?_
  · simp only [convex_measure_eq_zero_lem_412, sub_neg_eq_add]; exact h.convex_measure_eq_lem_2732 (by linarith)
  · rw [convex_measure_eq_zero_lem_802, convex_measure_eq_zero_lem_802]; linarith [h.convex_measure_eq_zero_lem_692]

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_124 (hx : ConvexMeasureShiftNs x x') (hn : ConvexMeasureShiftNs n n') (h : WittSubspacePointsNs4 n n' x') (h' : WittSubspacePointsNs4 x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16 x' n', abs_le_lem_16 x n, (convex_measure_eq_lem_916 hx).1,
    (convex_measure_eq_lem_916 hn).1]
  linarith [(hn.polynomial_rings_iff_lem_330 x').1 h, (hx.polynomial_rings_iff_lem_330 n).1 h', convex_measure_eq_lem_500 x' n, convex_measure_eq_lem_500 n x]

theorem convex_measure_lt_lem_384 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : FilteredRingGrading L) :
    (c • x).convex_measure_le_lem_8 (c * A) = c • x.convex_measure_le_lem_8 A := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [convex_measure_le_lem_2954, convex_measure_eq_lem_7182 hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem abs_integral_eq_lem_8 (x y : FilteredRingGrading L) :
    ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y = ∫ a, convexMeasureDef_34 (x.step a) (y.step a) := by
  have hyx := integral_eq_lem_412 y x
  rw [measurable_tendsto_mono_eq_lem x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, convex_measure_eq_lem_1384]
  rw [integral_add (integrable_eq_lem_178 x y) (integrable_eq_lem_178 y x), ← integral_eq_lem_412,
    ← hyx]
  exact integral_add ((integrable_eq_lem_210 x y).sub (integrable_eq_lem_126 x y)).pos_part
    ((integrable_eq_lem_126 x y).sub (integrable_eq_lem_210 x y)).pos_part

theorem convex_measure_le_lem_4082 {R η : ℝ} (hR : 0 ≤ R) (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (convex_measure_le_lem_3026 _ _).trans (h 0)
  have core_arithmetic_eq_lem_3242 : ∀ a, a ∉ Ioc (-R) R → convexMeasureDef_34 (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, ConvexMeasureNs2062.convexMeasureDef_34]
    · simp [hx.high a h, hy.high a h, ConvexMeasureNs2062.convexMeasureDef_34]
  have hI : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero core_arithmetic_eq_lem_3242]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (convex_measure_le_lem_3026 _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := abs_integral_eq_lem_8 x y ▸ (abs_integral_le_lem_4 hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem convex_measure_le_lem_416 {η : ℝ} (h : ∀ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.convex_measure_le_lem_8 A) + dist y (y.convex_measure_le_lem_8 A) + 2 * A * √η := by
  have hc : dist (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) ≤ 2 * A * √η := by
    refine convex_measure_le_lem_4082 A.2 (convex_measure_prop_lem_1338 x A) (convex_measure_prop_lem_1338 y A) (fun a => ?_)
    rw [convex_measure_le_lem_2954, convex_measure_le_lem_2954]
    split_ifs <;> first | exact h a | simpa [ConvexMeasureNs2062.convexMeasureDef_34] using (convex_measure_le_lem_3026 _ _).trans (h 0)
  linarith [dist_triangle4 x (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) y, dist_comm (y.convex_measure_le_lem_8 A) y]

theorem convex_measure_eq_lem_3606 {L' : Type*} [CoreArithmeticExtendNs4 L'] {y : FilteredRingGrading L'} (h : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2) (A : ℝ≥0) :
    dist x (x.convex_measure_le_lem_8 A) = dist y (y.convex_measure_le_lem_8 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, measurable_abs_integral_le_lem_2, measurable_abs_integral_le_lem_2, h]

private theorem tendsto_eq_zero_of_cont_lem (w : FilteredRingGrading L) : Continuous fun z : FilteredRingGrading L => tensorLiouvilleDef_126 z w := by
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  fun_prop

private theorem convex_measure_eq_zero_of_tendsto_lem {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne coeff_ne_zero_of_val_lem)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem convex_measure_eq_lem_2762 {V : FilteredRingGrading L}
    (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 V y) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (f (V.step a))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 (propIndicator (V.step a)) y := by
  set g : ℝ → ℝ := fun b => tensorLiouvilleDef_126 (propIndicator (f (V.step b))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) - tensorLiouvilleDef_126 (propIndicator (V.step b)) y
  have matrixLinearDef_936 : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [convex_measure_eq_lem_568] using (convex_measure_le_lem_168 f core_arithmetic_eq_lem_15176 ht (propIndicator (V.step b)) y).1)
  have hA := integrable_le_lem_10 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y)
  have hB := integrable_le_lem_10 V y
  have matrix_linear_eq_lem_6410 : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, convex_measure_eq_lem_466, convex_measure_eq_lem_2214])
  have h_eq_hyp_1192 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg matrixLinearDef_936 matrix_linear_eq_lem_6410).1 (le_antisymm ?_ (integral_nonneg matrixLinearDef_936))
    have := sub_nonpos.2 h
    rw [integrable_integral_le_lem_6 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V), integrable_integral_le_lem_6 V y, ← integral_sub hA hB] at this
    simpa [g, convex_measure_eq_lem_466, convex_measure_eq_lem_2214] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, convex_measure_eq_lem_466, g] using
      (((tendsto_eq_zero_of_cont_lem _).tendsto _).comp (tendsto_lt_lem_8 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) a)).sub
        (((tendsto_eq_zero_of_cont_lem y).tendsto _).comp (tendsto_lt_lem_8 V a))
  exact sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem h_eq_hyp_1192 gc)

theorem convex_measure_eq_lem_2352 {V : FilteredRingGrading L}
    (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 x y := by
  rw [integrable_integral_le_lem_6 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x), integrable_integral_le_lem_6 x y]
  simp only [convex_measure_eq_lem_466, convex_measure_eq_lem_2214]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, convex_measure_eq_lem_2104, convex_measure_eq_lem_2214]
  · simp [e, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_478]
  · rw [e]; exact convex_measure_eq_lem_2762 f core_arithmetic_eq_lem_15176 ht h b
end Map

end FilteredRingGrading
end PlacedTensorLiouville
