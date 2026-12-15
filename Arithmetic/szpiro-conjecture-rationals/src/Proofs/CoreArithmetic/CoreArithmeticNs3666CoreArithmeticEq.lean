module

public import Proofs.CoreArithmetic.CoreArithmeticNs3666ConvexMeasureEq
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y z : X} {𝒦 : Set X}

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [ConvexMeasureNs1122.convex_measure_eq_lem_4540 (convex_measure_eq_zero_lem_706 h a) (convex_measure_eq_zero_lem_706 h b) (hx.abs_eq_lem_10 a) (hy.abs_eq_lem_10 a) (hx.abs_eq_lem_10 b)
    (hy.abs_eq_lem_10 b) (((convex_measure_eq_lem_1828 h).smul a).abs_eq_lem_10 b), convex_measure_mem_lem_142]

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) :
    tensorLiouvilleDef_126 z (x ⊞₂ a • n) = tensorLiouvilleDef_126 z x + a * tensorLiouvilleDef_126 z n := by
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h a) (hx.abs_eq_lem_10 a) (hz.abs_eq_lem_10 a), convex_measure_eq_lem_5064]

theorem CoreArithmeticNs488.shift (flat : CoreArithmeticNs488 𝒦) (h : n ⊞₂ n' = 0) (abs_le_lem_984 : ∀ x ∈ 𝒦, ConvexMeasureNs1122 n n' x) :
    CoreArithmeticNs488 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [convex_measure_eq_lem_5054, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 h (abs_le_lem_984 x hx) (abs_le_lem_984 y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have matrix_le_lem_204 : ConvexMeasureNs1122 n n' (z ⊞₂ c • n) := ConvexMeasureNs1122.box h (abs_le_lem_984 z hz) ((convex_measure_eq_lem_1828 h).smul c)
    have inner : ∀ u ∈ 𝒦, tensorLiouvilleDef_126 (z ⊞₂ c • n) u = tensorLiouvilleDef_126 z u + c * tensorLiouvilleDef_126 n u := fun u hu => by
      rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 h (abs_le_lem_984 z hz) (abs_le_lem_984 u hu), convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 u]
    rw [ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 h (abs_le_lem_984 x hx) (abs_le_lem_984 y hy), ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 h (abs_le_lem_984 _ hxy) matrix_le_lem_204, ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 h (abs_le_lem_984 x hx) matrix_le_lem_204,
      ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 h (abs_le_lem_984 y hy) matrix_le_lem_204, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      ConvexMeasureNs1122.convex_measure_eq_lem_5946 h (abs_le_lem_984 x hx) (abs_le_lem_984 y hy), NNReal.coe_add]
    ring

end PlacedTensorLiouville.CoreArithmeticNs3666
