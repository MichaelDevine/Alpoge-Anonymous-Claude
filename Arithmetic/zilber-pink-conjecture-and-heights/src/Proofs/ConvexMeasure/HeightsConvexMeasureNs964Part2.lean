module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart11

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

structure ConvexMeasureNs964 {X Y : Type*} [ConvexMeasureNs1358 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] (ι : X → Y) : Prop where
  tensorLiouvilleDef_126 : ∀ x z, CoreArithmeticNs3666.tensorLiouvilleDef_126 (ι x) (ι z) = tensorLiouvilleDef_126 x z

namespace ConvexMeasureNs964
variable {X Y : Type*} [ConvexMeasureNs1358 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {ι : X → Y}
  (h : ConvexMeasureNs964 ι)
include h

omit [CoreArithmeticNs176 Y] in
theorem finrank_abs_zmod_eq_lem (x : X) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x) ^ 2 = ConvexMeasureNs1358.tensorLiouvilleDef_126 x x := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, h.tensorLiouvilleDef_126]
omit [CoreArithmeticNs176 Y] in
theorem norm_integral_eq_of_measurable_lem (x : X) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x) = norm_integral_eq_of_measurable_lem x := by
  rw [← sq_eq_sq₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) dist_nonneg, h.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
omit [CoreArithmeticNs176 Y] in
theorem convex_measure_eq_zero_lem_24 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, CoreArithmeticNs3666.abs_le_lem_16, ConvexMeasureNs1358.integral_eq_lem_174, h.finrank_abs_zmod_eq_lem,
    h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126]
omit [CoreArithmeticNs176 Y] in
theorem mvpoly_poly_eq_lem_20 : ι 0 = 0 := by
  rw [← CoreArithmeticNs3666.convex_measure_iff_lem_82, h.norm_integral_eq_of_measurable_lem]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  simp only [mul_pow, h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.convex_measure_le_lem_1476, ConvexMeasureNs1358.convex_measure_eq_lem_5838]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have polynomial_rings_not_lem_24 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x ⊞₂ ι z) ^ 2 = ConvexMeasureNs1358.tensorLiouvilleDef_126 (x ⊞ z) (x ⊞ z) := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, h.finrank_abs_zmod_eq_lem, h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.prop_fld_1570]
  refine CoreArithmeticNs3666.convex_measure_eq_lem_7478 ?_ ?_
  · exact (sq_le_sq₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)).1 (by rw [polynomial_rings_not_lem_24, h.finrank_abs_zmod_eq_lem])
  · rw [polynomial_rings_not_lem_24, h.tensorLiouvilleDef_126, h.tensorLiouvilleDef_126]
    linarith [ConvexMeasureNs1358.prop_fld_1086 x x z, ConvexMeasureNs1358.prop_fld_1086 z x z, ConvexMeasureNs1358.prop_fld_1570 x z,
      ConvexMeasureNs1358.convex_measure_eq_lem_500 (x ⊞ z) x, ConvexMeasureNs1358.convex_measure_eq_lem_500 (x ⊞ z) z, ConvexMeasureNs1358.convex_measure_eq_lem_500 z x]
end ConvexMeasureNs964

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {u : ℕ → ℕ} (P : S.d.ConvexMeasureNs446 R.U u S.lam)

theorem convex_measure_eq_lem_1232 {x z : S.convexMeasureDef_686} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z)
    (sl : S.A.TensorLiouvilleNs118 S.lam c y) (sl' : S.A.TensorLiouvilleNs118 S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.tendsto_eq_lem_554 h')
  simpa using P.tendsto_eq_lem_468 _ y y' 1 (ConvexMeasureNs536.convex_measure_prop_lem_1310 sl (le_max_left c c'))
    (ConvexMeasureNs536.convex_measure_prop_lem_1310 sl' (le_max_right c c'))
theorem convex_measure_eq_lem_3862 : ∃ ι : S.X → FilteredRingGrading P.𝔏, ConvexMeasureNs964 ι ∧ (∀ x, (ι x).matrix_linear_eq_lem_3254 = ι x) ∧
    ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.core_arithmetic_eq_lem_244 a
  have ex : ∀ d : D, ∃ c y, S.CoreArithmeticNs42 y d.1.1 ∧ S.A.TensorLiouvilleNs118 S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := convex_measure_exists_lem_30 d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq polynomial_rings_eq_lem_5442 using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    convex_measure_eq_lem_1232 P (hq d) (hq d') (polynomial_rings_eq_lem_5442 d) (polynomial_rings_eq_lem_5442 d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.convex_measure_eq_lem_4594.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → FilteredRingGrading P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, convex_measure_mem_lem_76 hy sl⟩).trans
      (dist_eq_zero.1 ((convex_measure_eq_lem_1232 P (hq _) hy (polynomial_rings_eq_lem_5442 _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine convex_measure_eq_of_cont_lem_32 (f := fun w : S.X × S.X => CoreArithmeticNs3666.tensorLiouvilleDef_126 (ι w.1) (ι w.2)) ?_
      ConvexMeasureNs1358.cont_eq_lem_206 ?_ x z
    · exact CoreArithmeticNs3666.cont_eq_lem_206.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.tendsto_eq_lem_532 c y y' sl sl') (hy.tendsto_eq_lem_540 hy')
  · have hm : (ι x).integrable_integral_eq_of_tendsto_lem = 0 := by
      refine convex_measure_eq_of_cont_lem_18 (f := fun w => (ι w).integrable_integral_eq_of_tendsto_lem) ?_ continuous_const ?_ x
      · exact (CoreArithmeticNs3666.cont_eq_lem_206.comp (continuous_const.prodMk hc)).congr fun w =>
          (FilteredRingGrading.convex_measure_eq_lem_1096 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.tendsto_eq_lem_386 c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, hm, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
