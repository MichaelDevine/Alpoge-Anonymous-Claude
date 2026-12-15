module

public import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs370PolyExists16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730
section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem convex_measure_le_lem_1470 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (x y : M.F) :
    dist (d.convexMeasureDef_370 (x ⊞₂ y)) (d.convexMeasureDef_370 x ⊞₂ d.convexMeasureDef_370 y) ^ 2 ≤ 2 * (tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) - tensorLiouvilleDef_126 x y) := by
  simp only [abs_le_lem_16, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048, convex_measure_le_lem_3988]
  linarith [convex_measure_le_lem_3684 (d.convexMeasureDef_370 (x ⊞₂ y)) (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y), d.convex_measure_iff_lem_230 (x ⊞₂ y) x, d.convex_measure_iff_lem_230 (x ⊞₂ y) y,
    convex_measure_le_lem_3684 x x y, convex_measure_le_lem_3684 y x y, convex_measure_eq_zero_lem_266 x, convex_measure_eq_zero_lem_266 y, convex_measure_eq_lem_500 x (x ⊞₂ y), convex_measure_eq_lem_500 y (x ⊞₂ y),
    convex_measure_eq_lem_500 x y]
variable (c : ConvexMeasureNs20 M) {x x' : M.F} (hx : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x) (hx' : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x')
  (y : M.F)
include hx
theorem convex_measure_le_lem_3478 : tensorLiouvilleDef_126 y x ≤ tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) x := by
  simpa only [convex_measure_eq_lem_5256 c hx] using c.core_arithmetic_le_of_poly_lem_2.convex_measure_iff_lem_230 y x
include hx'
theorem convex_measure_le_lem_4336 : defect x x' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) ≤ defect x x' y := by
  unfold defect; linarith [convex_measure_le_lem_3478 c hx y, convex_measure_le_lem_3478 c hx' y]
omit hx in
theorem convex_measure_le_lem_348 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs x x') : tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) x ≤ tensorLiouvilleDef_126 y x + defect x x' y := by
  unfold defect; linarith [convex_measure_le_lem_3478 c hx' y, convex_measure_le_lem_3018 matrix_linear_eq_lem_3368 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)]
end General
structure ConvexMeasureNs28 (X : ConvexMeasureNs34 a) (c : ConvexMeasureNs20 M) : Prop where
  inv : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z = c.z ∧ a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z' = c.z'
  polynomial_rings_prop_lem_2038 : ∀ i ≤ 1, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.f i) ∧ FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.h i)
namespace ConvexMeasureNs28
variable {X : ConvexMeasureNs34 a} {c : ConvexMeasureNs20 M} (h : ConvexMeasureNs28 X c) {η : ℝ} (Φ : TensorLiouvilleUltraNs X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_1516 (g : MatrixLinearNs2728 p) (y : M.F) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) y) :=
  convex_measure_prop_lem_1258 c (a.hom _) (a.matrixLinearDef_900 _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem abs_eq_lem_1328 (i : ℕ) (hi : i ≤ 2) :
    FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.f i) ∧ FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.polynomial_rings_prop_lem_2038 0 (by norm_num)
  · exact h.polynomial_rings_prop_lem_2038 1 le_rfl
  have hz := h.inv (primeDef_232 p 0 1)
  rw [matrix_linear_iff_lem_708, zmod_eq_lem_886, zmod_eq_lem_886] at hz
  have k := h.polynomial_rings_prop_lem_2038 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← convex_measure_eq_lem_3572, ← zmod_ne_zero_lem_76, ← hz.1, ← hz.2]
  exact ⟨(convex_measure_prop_lem_716 _ _).2 k.1, (convex_measure_prop_lem_716 _ _).2 k.2⟩
theorem abs_le_lem_984 (i : ℕ) (hi : i ≤ 2) : defect (X.f i) (X.h i) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) ≤ η :=
  (convex_measure_le_lem_4336 c (h.abs_eq_lem_1328 i hi).1 (h.abs_eq_lem_1328 i hi).2 Φ.H₀).trans (Φ.abs_le_lem_984 i hi)
theorem abs_le_lem_1332 :
    |tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) (X.f 0) + tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) (X.f 1) - (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2| ≤
      3 * η := by
  have linear_recurrence_eq_lem_476 := h.polynomial_rings_prop_lem_2038 0 (by norm_num)
  have linear_recurrence_eq_lem_486 := h.polynomial_rings_prop_lem_2038 1 le_rfl
  have matrix_linear_le_lem_2040 : FilteredRingGrading.ConvexMeasureShiftNs (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← convex_measure_eq_lem_3572, ← zmod_ne_zero_lem_76]
    exact (convex_measure_eq_lem_2072 _ _).2 X.matrix_linear_eq_lem_3368
  have := abs_le.1 Φ.abs_le_fld; rw [abs_le]
  constructor <;> linarith [convex_measure_le_lem_3478 c linear_recurrence_eq_lem_476.1 Φ.H₀, convex_measure_le_lem_3478 c linear_recurrence_eq_lem_486.1 Φ.H₀,
    convex_measure_le_lem_348 c linear_recurrence_eq_lem_476.2 Φ.H₀ X.matrix_linear_eq_lem_3368, convex_measure_le_lem_348 c linear_recurrence_eq_lem_486.2 Φ.H₀ matrix_linear_le_lem_2040, Φ.abs_le_lem_984 0 (by norm_num),
    Φ.abs_le_lem_984 1 (by norm_num), (abs_nonneg _).trans Φ.abs_le_fld]
omit h in
theorem convex_measure_le_lem_1744 (s) :
    defect (X.f 0) (X.h 0) (Φ.H (absZmodDef_34 s)) ≤ η ∧ norm_integral_eq_of_measurable_lem (Φ.H (absZmodDef_34 s)) ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η := by
  obtain ⟨g, hg⟩ := abs_eq_of_zmod_lem_4 s
  rw [← hg, ← Φ.prop_fld_2368 g _ (matrix_linear_ne_zero_lem 0)]
  have e : ∀ u w, tensorLiouvilleDef_126 (a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) u) (a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) w) = tensorLiouvilleDef_126 u w :=
    fun u w => convex_measure_eq_lem_2520 _ _ u w
  have n : norm_integral_eq_of_measurable_lem (a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.H₀) = norm_integral_eq_of_measurable_lem Φ.H₀ := convex_measure_eq_lem_3402 _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← convex_measure_eq_lem_1458 X g, ← convex_measure_eq_lem_3106 X g]
  simpa only [defect, e] using Φ.abs_le_lem_984 0 (by norm_num)
theorem convex_measure_le_lem_3830 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have linear_recurrence_eq_lem_476 := h.polynomial_rings_prop_lem_2038 0 (by norm_num)
  have key := convex_measure_le_lem_1470 c.core_arithmetic_le_of_poly_lem_2 (Φ.H (absZmodDef_34 s)) (t • X.h 0)
  rw [ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5256 c linear_recurrence_eq_lem_476.2, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064] at key
  have up := convex_measure_le_lem_348 c linear_recurrence_eq_lem_476.1 (Φ.H (absZmodDef_34 s)) ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_eq_lem_3368)
  have hd := (convex_measure_le_lem_1744 Φ s).1
  unfold defect at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (convex_measure_le_lem_3478 c linear_recurrence_eq_lem_476.2 (Φ.H (absZmodDef_34 s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem CombinatoricsGraphNs350 (hM : M.mass_2 = 1) : (p ^ 2 + p + 1) * (X.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) ≤
    zmodDef_400 (fun s => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0)))) := by
  have hP := Φ.CombinatoricsGraphNs350
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have core_arithmetic_prop_lem_852 : ∀ u v : M.F, norm_integral_eq_of_measurable_lem (u ⊞₂ v) ≤ norm_integral_eq_of_measurable_lem u + norm_integral_eq_of_measurable_lem v := fun u v => by
    simpa only [norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_2852] using convex_measure_eq_lem_7224 u v 0 0
  have nb : ∀ s, norm_integral_eq_of_measurable_lem (Φ.H (absZmodDef_34 s)) + norm_integral_eq_of_measurable_lem (t • X.h 0) ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0) :=
    fun s => by
    rw [convex_measure_eq_lem_6884, (convex_measure_eq_lem_916 X.matrix_linear_eq_lem_3368).1]
    nlinarith [(convex_measure_le_lem_1744 Φ s).2, convex_measure_eq_zero_lem_728 (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0
  set G := fun s => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ t • X.h 0
  have hA := (convex_measure_le_of_zmod_lem_152 hM c.core_arithmetic_le_of_poly_lem_2 F).trans ((sum_le_lem_704 _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => convex_measure_le_lem_3830 h Φ ht s).trans
      (card_zmod_eq_of_sum_lem_2 _).le)))
  have hAC := (sum_le_lem_1134 F).trans ((Finset.sum_le_sum fun s _ => (core_arithmetic_prop_lem_852 _ _).trans (nb s)).trans
    (card_zmod_eq_of_sum_lem_2 _).le)
  have hBC := (sum_le_lem_1134 G).trans ((Finset.sum_le_sum fun s _ => (core_arithmetic_prop_lem_852 _ _).trans
    (by rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048]; exact nb s)).trans (card_zmod_eq_of_sum_lem_2 _).le)
  have h_ne_zero_hyp_1368 : 0 ≤ zmodDef_400 F := convex_measure_eq_zero_lem_728 _
  have hB0 : 0 ≤ zmodDef_400 G := convex_measure_eq_zero_lem_728 _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg h_ne_zero_hyp_1368 hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end ConvexMeasureNs28
theorem convex_measure_prop_lem_1208 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {n n' : N.F}
    (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x)) (y : M.F) :
    tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) n ≤ tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)) n := by
  obtain ⟨c', hz, hz'⟩ := convex_measure_prop_lem_284 c φ hφ
  rw [convex_measure_prop_lem_1258 c φ hφ c' hz hz' y]
  exact convex_measure_le_lem_3478 c' (convex_measure_prop_lem_638 c'.matrix_linear_eq_lem_3368 hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem convex_measure_eventually_of_cont_lem {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
