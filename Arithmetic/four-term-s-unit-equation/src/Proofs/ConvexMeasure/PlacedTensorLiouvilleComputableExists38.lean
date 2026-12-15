module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs2026.ConvexMeasureNs836
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {r r' : ℕ}

theorem computable_exists_lem_38 (h : ConvexMeasureNs836 z r) : z.ConvexMeasureNs78 r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem convex_measure_le_lem_4340 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.ConvexMeasureNs78 r) : ConvexMeasureNs836 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem core_arithmetic_le_lem_78 (h : ConvexMeasureNs836 z r) (le : r ≤ r') : ConvexMeasureNs836 z r' := convex_measure_le_lem_4340 h.1 (h.computable_exists_lem_38.mono (Nat.cast_le.2 le))

theorem sum_integral_mem_lem_10 (h : ConvexMeasureNs836 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (convex_measure_iff_lem_166.2 h).sum_integral_mem_lem_10 one_pos χ h₀ h₁ (r := r) (by simp)

theorem convex_measure_eq_lem_6082 {y : M.F} (hy : ConvexMeasureNs836 y r) (hz : ConvexMeasureNs836 z r') : ConvexMeasureNs836 (y ⊞₂ z) (r + r') :=
  convex_measure_iff_lem_166.1 (Nat.cast_add (R := ℝ) r r' ▸ (convex_measure_iff_lem_166.2 hy).box one_pos (convex_measure_iff_lem_166.2 hz))
end ConvexMeasureNs2026.ConvexMeasureNs836

namespace MatrixLinearNs110.TensorLiouvilleNs118
variable {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem core_arithmetic_le_lem_78 (h : A.TensorLiouvilleNs118 lam c y) (le : c ≤ c') : A.TensorLiouvilleNs118 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.core_arithmetic_le_lem_78 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c' z) : A.TensorLiouvilleNs118 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.convex_measure_eq_lem_6082 (hz J).2⟩

theorem matrix_linear_eq_lem_120 (hy : A.TensorLiouvilleNs118 lam c y) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : A.TensorLiouvilleNs118 lam c fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J) :=
  fun J => ⟨(hy J).1.matrix_linear_eq_lem_120 _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _), (congrArg _ (hy J).2.2.2).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _)⟩

theorem const (A : MatrixLinearNs110) (lam : ℕ → ℕ) : A.TensorLiouvilleNs118 lam 1 fun J => FilteredRingGrading.const (lam J) := fun J => by
  refine ⟨by simpa only [FilteredRingGrading.convex_measure_eq_lem_6068] using ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20.convex_measure_eq_lem_126 (lam J), .convex_measure_le_lem_4340 (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [FilteredRingGrading.convex_measure_le_lem_3048, this]
  · exact fun a ha => FilteredRingGrading.convex_measure_lt_lem_302 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => FilteredRingGrading.convex_measure_le_lem_886 (by simpa using ha)

theorem computable_exists_lem_38 (h : A.TensorLiouvilleNs118 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).ConvexMeasureNs78 c := by
  refine ((h J).2.computable_exists_lem_38.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end MatrixLinearNs110.TensorLiouvilleNs118

theorem FilteredRingGrading.convex_measure_eq_lem_1524 {L : Type*} [CoreArithmeticExtendNs4 L] {n : ℕ} (hn : n ≠ 0) (y : FilteredRingGrading L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by simpa using hn)]
  simp

end PlacedTensorLiouville
