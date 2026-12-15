module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

structure ConvexMeasureNs964 {X Y : Type*} [ConvexMeasureNs1358 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] (ι : X → Y) : Prop where
  tensorLiouvilleDef_126 : ∀ x z, CoreArithmeticNs3666.tensorLiouvilleDef_126 (ι x) (ι z) = tensorLiouvilleDef_126 x z

namespace ConvexMeasureNs964
variable {X Y : Type*} [ConvexMeasureNs1358 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {ι : X → Y} (h : ConvexMeasureNs964 ι)
include h

omit [CoreArithmeticNs176 Y] in
theorem finrank_abs_zmod_eq_lem (x : X) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x) ^ 2 = ConvexMeasureNs1358.tensorLiouvilleDef_126 x x := by rw [← convex_measure_eq_zero_lem_266, h.tensorLiouvilleDef_126]

omit [CoreArithmeticNs176 Y] in
theorem norm_integral_eq_of_measurable_lem (x : X) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x) = norm_integral_eq_of_measurable_lem x := by
  rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) dist_nonneg, h.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]

omit [CoreArithmeticNs176 Y] in
theorem convex_measure_eq_zero_lem_24 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, h.finrank_abs_zmod_eq_lem, h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.integral_eq_lem_174]

omit [CoreArithmeticNs176 Y] in
theorem mvpoly_poly_eq_lem_20 : ι 0 = 0 := convex_measure_iff_lem_82.1 (by rw [h.norm_integral_eq_of_measurable_lem, Heights.norm_integral_eq_of_measurable_lem, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, abs_le_lem_16, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_lem_5064, h.finrank_abs_zmod_eq_lem,
    h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.convex_measure_eq_lem_5838, ConvexMeasureNs1358.convex_measure_le_lem_1476]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ι x ⊞₂ ι z) ^ 2 = ConvexMeasureNs1358.tensorLiouvilleDef_126 (x ⊞ z) (x ⊞ z) := by
    rw [convex_measure_le_lem_3988, h.finrank_abs_zmod_eq_lem, h.finrank_abs_zmod_eq_lem, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.prop_fld_1570]
  refine convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [e, h.finrank_abs_zmod_eq_lem])) ?_
  rw [e, h.tensorLiouvilleDef_126, h.tensorLiouvilleDef_126, ConvexMeasureNs1358.prop_fld_1570, ConvexMeasureNs1358.convex_measure_eq_lem_500 (x ⊞ z), ConvexMeasureNs1358.convex_measure_eq_lem_500 (x ⊞ z)]
  linarith [ConvexMeasureNs1358.prop_fld_1086 x x z, ConvexMeasureNs1358.prop_fld_1086 z x z, ConvexMeasureNs1358.convex_measure_eq_lem_500 x z]
end ConvexMeasureNs964

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {u : ℕ → ℕ} (P : S.d.ConvexMeasureNs446 R.U u S.lam)

theorem convex_measure_eq_lem_1232 {x z : S.convexMeasureDef_686} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) (h' : S.CoreArithmeticNs42 y' z)
    (sl : S.A.TensorLiouvilleNs118 S.lam c y) (sl' : S.A.TensorLiouvilleNs118 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendsto_eq_lem_468 (max c c') y y' 1 (ConvexMeasureNs536.convex_measure_prop_lem_1310 sl (le_max_left _ _))
    (ConvexMeasureNs536.convex_measure_prop_lem_1310 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_eq_lem_554 h')

theorem convex_measure_eq_lem_3862 : ∃ ι : S.X → FilteredRingGrading P.𝔏, ConvexMeasureNs964 ι ∧ (∀ x, (ι x).matrix_linear_eq_lem_3254 = ι x) ∧
    ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.core_arithmetic_eq_lem_244 a), ∃ y c, S.CoreArithmeticNs42 y x.1.1 ∧ S.A.TensorLiouvilleNs118 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := convex_measure_exists_lem_30 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have IsSumZmodLePred8 : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (convex_measure_eq_lem_1232 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.convex_measure_eq_lem_4594.lipschitzWith_extend IsSumZmodLePred8).continuous
  have val : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y →
      S.convex_measure_eq_lem_4594.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := convex_measure_mem_lem_76 h sl'
    rw [S.convex_measure_eq_lem_4594.extend_eq IsSumZmodLePred8.continuous ⟨x, mem⟩, ← dist_eq_zero, convex_measure_eq_lem_1232 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine convex_measure_eq_of_cont_lem_32 (f := fun p => CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.convex_measure_eq_lem_4594.extend _ p.1) (S.convex_measure_eq_lem_4594.extend _ p.2))
      (g := fun p => tensorLiouvilleDef_126 p.1 p.2) (cont_eq_lem_206.comp (cont.prodMap cont)) ConvexMeasureNs1358.cont_eq_lem_206
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendsto_eq_lem_532 c y y' sl sl') (h.tendsto_eq_lem_540 h')
  · have mean : Continuous (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem : FilteredRingGrading P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, FilteredRingGrading.convex_measure_le_lem_2794 P.v.convex_measure_eq_lem_1214 a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.convex_measure_eq_lem_4594.extend (fun x => P.cls (r x)) x).integrable_integral_eq_of_tendsto_lem = 0 := by
      refine convex_measure_eq_of_cont_lem_18 (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendsto_eq_lem_386 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, zero, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
