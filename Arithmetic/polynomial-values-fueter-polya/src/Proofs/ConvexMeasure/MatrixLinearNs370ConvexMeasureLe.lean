module

public import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370PolyExists16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
open ConvexMeasureNs34
namespace ConvexMeasureNs1730

section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem convex_measure_le_lem_1470 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (x y : M.F) :
    dist (d.convexMeasureDef_370 (x ⊞₂ y)) (d.convexMeasureDef_370 x ⊞₂ d.convexMeasureDef_370 y) ^ 2 ≤ 2 * (tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) - tensorLiouvilleDef_126 x y) := by
  have self (u v : M.F) : tensorLiouvilleDef_126 (u ⊞₂ v) u = norm_integral_eq_of_measurable_lem u ^ 2 + tensorLiouvilleDef_126 u v := by
    rw [tensorLiouvilleDef_126, dist_comm, convex_measure_le_lem_3588, convex_measure_le_lem_3988]; ring
  have h₁ := convex_measure_le_lem_2206 d (x ⊞₂ y) x
  have h₂ := convex_measure_le_lem_2206 d (x ⊞₂ y) y
  have h₃ := convex_measure_le_lem_3684 (d.convexMeasureDef_370 (x ⊞₂ y)) (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y)
  rw [self] at h₁
  rw [convex_measure_eq_lem_5090 x, self, convex_measure_eq_lem_5090 y, convex_measure_eq_lem_500 y] at h₂
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, convex_measure_le_lem_3988]
  linarith
variable (c : ConvexMeasureNs20 M) {x x' : M.F} (hx : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x) (hx' : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x') (y : M.F)
include hx
theorem convex_measure_le_lem_3478 : tensorLiouvilleDef_126 y x ≤ tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) x := by
  simpa only [convex_measure_eq_lem_5256 c hx] using convex_measure_le_lem_2206 c.core_arithmetic_le_of_poly_lem_2 y x
include hx'
theorem convex_measure_le_lem_4336 : defect x x' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) ≤ defect x x' y := by
  rw [defect, defect]; linarith [convex_measure_le_lem_3478 c hx y, convex_measure_le_lem_3478 c hx' y]
omit hx in
theorem convex_measure_le_lem_348 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs x x') : tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) x ≤ tensorLiouvilleDef_126 y x + defect x x' y := by
  rw [defect]; linarith [convex_measure_le_lem_3478 c hx' y, matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)]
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
  convex_measure_prop_lem_1258 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem abs_eq_lem_1328 (i : ℕ) (hi : i ≤ 2) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.f i) ∧ FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.polynomial_rings_prop_lem_2038 i (by omega)
  have swap : polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 1) = primeDef_232 p 1 2 := matrix_linear_iff_lem_708 matrixLinearDef_636 0 1
  obtain ⟨hz, hz'⟩ := h.inv (primeDef_232 p 0 1)
  have hf := convex_measure_eq_lem_3572 X 1 2 1
  have hh := zmod_ne_zero_lem_76 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(convex_measure_prop_lem_716 _ _).2 (h.polynomial_rings_prop_lem_2038 1 le_rfl).1, (convex_measure_prop_lem_716 _ _).2 (h.polynomial_rings_prop_lem_2038 1 le_rfl).2⟩
theorem abs_le_lem_984 (i : ℕ) (hi : i ≤ 2) : defect (X.f i) (X.h i) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) ≤ η :=
  (convex_measure_le_lem_4336 c (h.abs_eq_lem_1328 i hi).1 (h.abs_eq_lem_1328 i hi).2 _).trans (Φ.abs_le_lem_984 i hi)
theorem abs_le_lem_1332 : |tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) (X.f 0) + tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) (X.f 1) - (p + 1) * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.polynomial_rings_prop_lem_2038 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.polynomial_rings_prop_lem_2038 1 le_rfl
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (X.f 1) (X.h 1) := X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.abs_le_fld
  rw [abs_le]
  constructor <;> linarith [convex_measure_le_lem_3478 c f₀ Φ.H₀, convex_measure_le_lem_3478 c f₁ Φ.H₀, convex_measure_le_lem_348 c h₀ Φ.H₀ X.matrix_linear_eq_lem_3368,
    convex_measure_le_lem_348 c h₁ Φ.H₀ matrix_linear_eq_lem_3368, Φ.abs_le_lem_984 0 (by omega), Φ.abs_le_lem_984 1 (by omega)]
omit h in
theorem convex_measure_le_lem_1744 (s) : defect (X.f 0) (X.h 0) (Φ.H (absZmodDef_34 s)) ≤ η ∧ norm_integral_eq_of_measurable_lem (Φ.H (absZmodDef_34 s)) ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η := by
  obtain ⟨g, hg⟩ := abs_eq_of_zmod_lem_4 s
  rw [← hg, ← Φ.prop_fld_2368 g _ (matrix_linear_ne_zero_lem 0)]
  refine ⟨?_, by rw [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_3402]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← convex_measure_eq_lem_1458 X g, ← convex_measure_eq_lem_3106 X g]
  simpa only [defect, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_2520] using Φ.abs_le_lem_984 0 (by omega)
theorem convex_measure_le_lem_3830 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.polynomial_rings_prop_lem_2038 0 zero_le_one
  have box := convex_measure_le_lem_1470 c.core_arithmetic_le_of_poly_lem_2 (Φ.H (absZmodDef_34 s)) (t • X.h 0)
  have IsCardSumLePred6 := convex_measure_le_lem_348 c f₀ (Φ.H (absZmodDef_34 s)) ((convex_measure_eq_lem_5090 _ _).trans X.matrix_linear_eq_lem_3368)
  have h_eq_hyp_8162 := (convex_measure_le_lem_1744 Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5256 c h₀, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064] at box
  rw [defect] at IsCardSumLePred6 h_eq_hyp_8162
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem CombinatoricsGraphNs350 (hM : M.mass_2 = 1) : (p ^ 2 + p + 1) * (X.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) ≤
    zmodDef_400 (fun s => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.CombinatoricsGraphNs350
  set T := zmodDef_400 fun s => Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0
  set T' := zmodDef_400 fun s => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H (absZmodDef_34 s)) ⊞₂ t • X.h 0
  have sum_ne_zero_of_abs_lem : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (convex_measure_le_of_zmod_lem_152 hM c.core_arithmetic_le_of_poly_lem_2 _).trans ((sum_le_lem_704 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.convex_measure_le_lem_3830 Φ ht s).trans_eq (card_zmod_eq_of_sum_lem_2 _)
  have label (s) : norm_integral_eq_of_measurable_lem (Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0) ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0) := by
    have := convex_measure_eq_lem_7224 (Φ.H (absZmodDef_34 s)) (t • X.h 0) 0 0
    rw [convex_measure_eq_lem_2852, ← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, convex_measure_eq_lem_6884, X.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0)] at this
    linarith [(convex_measure_le_lem_1744 Φ s).2, mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0)) :=
    (sum_le_lem_1134 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (card_zmod_eq_of_sum_lem_2 _))
  have hT : 0 ≤ T := convex_measure_eq_zero_lem_728 _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem hT, sq_nonneg (T - T')]
end ConvexMeasureNs28

theorem convex_measure_prop_lem_1208 (c : ConvexMeasureNs20 M) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {n n' : N.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x)) (y : M.F) :
    tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) n ≤ tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)) n := by
  obtain ⟨c', hz, hz'⟩ := convex_measure_prop_lem_284 c φ hφ
  rw [convex_measure_prop_lem_1258 c φ hφ c' hz hz']
  exact convex_measure_le_lem_3478 c' (convex_measure_prop_lem_638 c'.matrix_linear_eq_lem_3368 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem convex_measure_eventually_of_cont_lem {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end ConvexMeasureNs1730
end PlacedTensorLiouville.MatrixLinearNs370
