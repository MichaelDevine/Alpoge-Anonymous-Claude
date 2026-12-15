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
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem sqrt_le_lem_68 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : IsConvexMeasureLePred54 f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem sqrt_le_lem_158 {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : IsConvexMeasureLePred54 f ≤ IsConvexMeasureLePred54 g :=
  sqrt_le_lem_68 (sqrt_le_lem_132 g) <| (convex_measure_le_lem_76 g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem sqrt_le_lem_88 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : IsConvexMeasureLePred54 (fun _ : ι => c) = c := by
  rw [IsConvexMeasureLePred54, Fintype.expect_const, Real.sqrt_sq hc]

theorem sqrt_le_lem_164 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : IsConvexMeasureLePred54 (fun i => c * f i) = c * IsConvexMeasureLePred54 f := by
  simp_rw [IsConvexMeasureLePred54, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem convex_measure_le_lem_1278 (f g : ι → ℝ) : IsConvexMeasureLePred54 (fun i => f i + g i) ≤ IsConvexMeasureLePred54 f + IsConvexMeasureLePred54 g := by
  refine sqrt_le_lem_68 (add_nonneg (sqrt_le_lem_132 f) (sqrt_le_lem_132 g)) ?_
  have hc : 𝔼 i, f i * g i ≤ IsConvexMeasureLePred54 f * IsConvexMeasureLePred54 g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, convex_measure_le_lem_76, convex_measure_le_lem_76]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem convex_measure_le_lem_4290 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : IsConvexMeasureLePred54 f ≤ IsConvexMeasureLePred54 g + (c + IsConvexMeasureLePred54 e) := by
  have := convex_measure_le_lem_1278 (fun _ : ι => c) e
  rw [sqrt_le_lem_88 hc] at this
  exact (sqrt_le_lem_158 h₀ h).trans ((convex_measure_le_lem_1278 g _).trans (add_le_add_right this _))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
