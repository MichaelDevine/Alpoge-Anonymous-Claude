module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs2026.ConvexMeasureNs836
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {r r' : ℕ}

theorem computable_exists_lem_38 (h : ConvexMeasureNs836 z r) : z.ConvexMeasureNs78 r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem convex_measure_le_lem_4340 (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.ConvexMeasureNs78 r) : ConvexMeasureNs836 z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem core_arithmetic_le_lem_78 (h : ConvexMeasureNs836 z r) (le : r ≤ r') : ConvexMeasureNs836 z r' :=
  h.mono le
theorem sum_integral_mem_lem_10 (h : ConvexMeasureNs836 z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.computable_exists_lem_38
  simpa using sum_integral_mem_lem_2 (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem convex_measure_eq_lem_6082 {y : M.F} (hy : ConvexMeasureNs836 y r) (hz : ConvexMeasureNs836 z r') : ConvexMeasureNs836 (y ⊞₂ z) (r + r') :=
  hy.box hz
end ConvexMeasureNs2026.ConvexMeasureNs836

namespace MatrixLinearNs110.TensorLiouvilleNs118
variable {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem core_arithmetic_le_lem_78 (h : A.TensorLiouvilleNs118 lam c y) (le : c ≤ c') : A.TensorLiouvilleNs118 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.core_arithmetic_le_lem_78 (by gcongr)⟩
theorem box (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c' z) :
    A.TensorLiouvilleNs118 lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.convex_measure_eq_lem_6082 (hz J).2⟩
private theorem convex_measure_le_lem_210 {w : A.M.F} {r : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 w r) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g w) r := by
  have e b := congrArg (FilteredRingGrading.step · b) (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 g)
  refine ⟨fun a => by simp only [ConvexMeasureNs210.convex_measure_eq_lem_2926, ← h.1 a], ?_, ?_⟩
  · simpa [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_ne_zero_lem_168, h.2.1] using e 0
  · simpa [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_ne_zero_lem_168, h.2.2] using e 1
theorem matrix_linear_eq_lem_120 (hy : A.TensorLiouvilleNs118 lam c y) (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) :
    A.TensorLiouvilleNs118 lam c fun J => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g J) (y J) :=
  fun J => ⟨(hy J).1.matrix_linear_eq_lem_120 _, convex_measure_le_lem_210 (hy J).2 _⟩
theorem const (A : MatrixLinearNs110) (lam : ℕ → ℕ) : A.TensorLiouvilleNs118 lam 1 fun J => FilteredRingGrading.const (lam J) := fun J =>
  ⟨by simpa [FilteredRingGrading.convex_measure_eq_lem_6068] using ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20.convex_measure_eq_lem_126 (A := A) (lam J : ℝ),
    by simpa [FilteredRingGrading.convex_measure_eq_lem_6068] using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.convex_measure_eq_lem_126 (lam J : ℤ)⟩
theorem computable_exists_lem_38 (h : A.TensorLiouvilleNs118 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).ConvexMeasureNs78 c := by
  refine ((h J).2.computable_exists_lem_38.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end MatrixLinearNs110.TensorLiouvilleNs118

theorem FilteredRingGrading.convex_measure_eq_lem_1524 {L : Type*} [CoreArithmeticExtendNs4 L] {n : ℕ} (hn : n ≠ 0) (y : FilteredRingGrading L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [FilteredRingGrading.convex_measure_eq_lem_7182, hn]
end PlacedTensorLiouville
