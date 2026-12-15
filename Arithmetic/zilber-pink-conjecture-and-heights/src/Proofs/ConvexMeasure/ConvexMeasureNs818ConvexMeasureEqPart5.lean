module

public import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1874

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {Y G W Y₁ Y₂ : ConvexMeasureNs34 a} {Φ : TensorLiouvilleUltraNs Y 0}
theorem convex_measure_eq_lem_1894 {ε : ℝ} (h : Y₁ = Y₂) (Φ : TensorLiouvilleUltraNs Y₁ ε) :
    ∃ Ψ : TensorLiouvilleUltraNs Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.matrixLinearDef_486 = Φ.matrixLinearDef_486 := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem convex_measure_prop_lem_490 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hn : Y.IsMatrixLinearEqPred1266 0 n) (hn' : Y.IsMatrixLinearEqPred1266 0 n')
    (hs : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (Y.F (absZmodDef_34 s))) (h₁ : Φ.MatrixLinearProductsNs 0 n) (h₂ : Φ.MatrixLinearProductsNs 0 n') :
    FilteredRingGrading.WittSubspacePointsNs4 n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.polynomial_rings_iff_lem_330 _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.matrix_linear_prop_lem_2440 (by linarith [h₁ hn, h₂ hn'])
theorem convex_measure_lt_lem_320 (hc : ConvexMeasureNs92 G Y) (h₁ : Φ.MatrixLinearProductsNs 0 (G.f 2)) (h₂ : Φ.MatrixLinearProductsNs 0 (G.h 2)) :
    G.IsMatrixLinearEqPred1266 2 Φ.H₀ :=
  convex_measure_prop_lem_490 (core_arithmetic_eq_lem_16966 G 2) (abs_eq_lem_1456 hc 0 2) (abs_eq_zero_lem_112 hc 0 2)
    (fun s => hc.symm.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 2) (by simp) (matrix_linear_ne_zero_of_zmod_lem_20 s)
      (.inl (by cases s <;> simp [absZmodDef_34]))) h₁ h₂
theorem zmod_eq_lem_1026 (hc : ConvexMeasureNs92 G Y) (h₁ : Φ.MatrixLinearProductsNs 0 G.V) (h₂ : Φ.MatrixLinearProductsNs 0 G.V') :
    FilteredRingGrading.WittSubspacePointsNs4 G.V G.V' Φ.H₀ :=
  convex_measure_prop_lem_490 G.matrix_linear_ne_zero_lem_712 ((core_arithmetic_eq_lem_16966 Y 0).convex_measure_eq_lem_6714 (abs_eq_lem_1456 hc 0 0) (abs_eq_lem_1456 hc 0 1))
    ((core_arithmetic_eq_lem_16966 Y 0).convex_measure_eq_lem_6714 (abs_eq_zero_lem_112 hc 0 0) (abs_eq_zero_lem_112 hc 0 1))
    (fun s => (hc.symm.matrix_linear_prop_lem_852 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_4304 {z : M.F} (h₀ : G.IsMatrixLinearEqPred1266 0 z) (hV : FilteredRingGrading.WittSubspacePointsNs4 G.V G.V' z) :
    G.IsMatrixLinearEqPred1266 1 z := by
  have o := core_arithmetic_eq_lem_16966 G 0
  have k := G.matrix_linear_eq_lem_12230
  have := (G.matrix_linear_ne_zero_lem_712.polynomial_rings_iff_lem_330 z).1 hV
  rw [V, V', convex_measure_eq_lem_5090 (G.f 0), convex_measure_eq_lem_5090 (G.h 0), o.convex_measure_le_lem_3684 k.2.2.1 h₀,
    o.symm.convex_measure_le_lem_3684 k.2.2.2.symm h₀.symm] at this
  exact ((core_arithmetic_eq_lem_16966 G 1).polynomial_rings_iff_lem_330 z).2 (by linarith [(o.polynomial_rings_iff_lem_330 z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_le_lem_2778 {i : ℕ} {z : M.F} (h : G.IsMatrixLinearEqPred1266 i z) :
    defect (G.f i) (G.h i) z ≤ 0 := by
  rw [defect, ((core_arithmetic_eq_lem_16966 G i).polynomial_rings_iff_lem_330 z).1 h, neg_zero]
theorem convex_measure_le_lem_2730 [IsAlgClosed K] (hM : M.mass_2 = 1) (h₁ : ConvexMeasureNs1172 Y W Y₁)
    (h₂ : ConvexMeasureNs1172 W Y₂ Y) (v₁ : Φ.ConvexMeasureNs106 0 Y₁) (v₂ : Φ.ConvexMeasureNs106 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * defect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * norm_integral_eq_of_measurable_lem (W.f 0)) ^ 2 := by
  have o := core_arithmetic_eq_lem_16966 Y 0
  have kf := abs_eq_lem_1456 h₁.1.symm 0 0
  have val_fld_1420 := abs_eq_zero_lem_112 h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.convex_measure_eq_lem_6714 o.convex_measure_eq_lem_3640 kf)
  have a₂ := v₂ (by rw [h₂.convex_measure_eq_lem_10.1]; exact o.convex_measure_eq_lem_6714 o.convex_measure_eq_lem_3640 val_fld_1420)
  rw [h₁.2.1, convex_measure_eq_lem_5090 (Y.f 0), o.convex_measure_eq_lem_4070 kf] at a₁
  rw [h₂.convex_measure_eq_lem_10.1, convex_measure_eq_lem_5090 (Y.f 0), o.convex_measure_eq_lem_4070 val_fld_1420, (core_arithmetic_eq_lem_16966 W 0).witt_subspace_eq_of_matrix_zmod_lem] at a₂
  have n₁ := h₁.2.1 ▸ convex_measure_le_lem_3988 (Y.f 0) (W.f 0)
  have n₂ := h₂.convex_measure_eq_lem_10.1 ▸ convex_measure_le_lem_3988 (Y.f 0) (W.h 0)
  rw [(core_arithmetic_eq_lem_16966 W 0).core_arithmetic_eq_lem_22350 (abs_eq_lem_1456 h₁.1 0 0), (core_arithmetic_eq_lem_16966 W 0).witt_subspace_eq_of_matrix_zmod_lem] at n₂
  simp only [convex_measure_eq_lem_6568 hM, zero_mul, add_zero] at a₁ a₂
  rw [defect, convex_measure_eq_lem_500 Φ.H₀, convex_measure_eq_lem_500 Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * norm_integral_eq_of_measurable_lem (W.f 0))]
theorem convex_measure_le_of_tendsto_lem_12 {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
