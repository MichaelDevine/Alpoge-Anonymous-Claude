module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {ι : Type} [Fintype ι]

def IsConvexMeasureLePred54 (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem sqrt_le_lem_132 (f : ι → ℝ) : 0 ≤ IsConvexMeasureLePred54 f := Real.sqrt_nonneg _

theorem convex_measure_le_lem_76 (f : ι → ℝ) : IsConvexMeasureLePred54 f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem sqrt_le_lem_68 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : IsConvexMeasureLePred54 f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem sqrt_le_lem_158 {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : IsConvexMeasureLePred54 f ≤ IsConvexMeasureLePred54 g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem sqrt_le_lem_88 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : IsConvexMeasureLePred54 (fun _ : ι => c) = c := by
  rw [IsConvexMeasureLePred54, Fintype.expect_const, Real.sqrt_sq hc]

theorem sqrt_le_lem_164 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : IsConvexMeasureLePred54 (fun i => c * f i) = c * IsConvexMeasureLePred54 f := by
  simp only [IsConvexMeasureLePred54, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem convex_measure_le_lem_1278 (f g : ι → ℝ) : IsConvexMeasureLePred54 (fun i => f i + g i) ≤ IsConvexMeasureLePred54 f + IsConvexMeasureLePred54 g := by
  refine sqrt_le_lem_68 (add_nonneg (sqrt_le_lem_132 f) (sqrt_le_lem_132 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ IsConvexMeasureLePred54 f * IsConvexMeasureLePred54 g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sqrt_le_lem_132 f) (sqrt_le_lem_132 g))).2
    rw [mul_pow, convex_measure_le_lem_76, convex_measure_le_lem_76]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, convex_measure_le_lem_76]
  linarith

theorem convex_measure_le_lem_4290 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : IsConvexMeasureLePred54 f ≤ IsConvexMeasureLePred54 g + (c + IsConvexMeasureLePred54 e) :=
  calc IsConvexMeasureLePred54 f ≤ IsConvexMeasureLePred54 fun i => g i + (c + e i) := sqrt_le_lem_158 h₀ h
    _ ≤ IsConvexMeasureLePred54 g + IsConvexMeasureLePred54 fun i => c + e i := convex_measure_le_lem_1278 _ _
    _ ≤ IsConvexMeasureLePred54 g + (IsConvexMeasureLePred54 (fun _ : ι => c) + IsConvexMeasureLePred54 e) := by gcongr; exact convex_measure_le_lem_1278 _ _
    _ = IsConvexMeasureLePred54 g + (c + IsConvexMeasureLePred54 e) := by rw [sqrt_le_lem_88 hc]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
