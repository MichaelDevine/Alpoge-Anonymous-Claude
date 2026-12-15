module

public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y z : X} {𝒦 : Set X}

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [ConvexMeasureNs1122.convex_measure_eq_lem_4540 (convex_measure_eq_zero_lem_706 h a) (convex_measure_eq_zero_lem_706 h b) (hx.abs_eq_lem_10 a) (hy.abs_eq_lem_10 a)
    (hx.abs_eq_lem_10 b) (hy.abs_eq_lem_10 b) (((convex_measure_eq_lem_1828 h).smul a).abs_eq_lem_10 b), convex_measure_mem_lem_142]

theorem ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) :
    tensorLiouvilleDef_126 z (x ⊞₂ a • n) = tensorLiouvilleDef_126 z x + a * tensorLiouvilleDef_126 z n := by
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h a) (hx.abs_eq_lem_10 a) (hz.abs_eq_lem_10 a), convex_measure_eq_lem_5064]

theorem CoreArithmeticNs488.shift (flat : CoreArithmeticNs488 𝒦) (h : n ⊞₂ n' = 0) (abs_le_lem_984 : ∀ x ∈ 𝒦, ConvexMeasureNs1122 n n' x) :
    CoreArithmeticNs488 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have suppCoeffSumDef_2 := convex_measure_eq_lem_1828 h
  have key : ∀ t s, ConvexMeasureNs1122 n n' t → ConvexMeasureNs1122 n n' s → ∀ a : ℝ≥0, tensorLiouvilleDef_126 t (s ⊞₂ a • n) = tensorLiouvilleDef_126 t s + a * tensorLiouvilleDef_126 t n :=
    fun t s ht hs a => ConvexMeasureNs1122.core_arithmetic_eq_lem_19308 h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [convex_measure_eq_lem_5054, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 h (abs_le_lem_984 x hx) (abs_le_lem_984 y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have polynomialRingsDef_452 := abs_le_lem_984 x hx
    have polynomial_rings_eq_of_mvpoly_poly_lem_1356 := abs_le_lem_984 y hy
    have core_arithmetic_eq_zero_lem_70 := abs_le_lem_984 z hz
    have h_eq_hyp_1184 := ConvexMeasureNs1122.box h polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356
    have tensorPower : ConvexMeasureNs1122 n n' (z ⊞₂ c • n) := ConvexMeasureNs1122.box h core_arithmetic_eq_zero_lem_70 (suppCoeffSumDef_2.smul c)
    have e1 : tensorLiouvilleDef_126 (z ⊞₂ c • n) (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y + c * (tensorLiouvilleDef_126 n x + tensorLiouvilleDef_126 n y) := by
      rw [convex_measure_eq_lem_500, key _ _ h_eq_hyp_1184 core_arithmetic_eq_zero_lem_70, convex_measure_eq_lem_500 (x ⊞₂ y) z, flat.add x hx y hy z hz,
        convex_measure_eq_lem_500 (x ⊞₂ y) n, ConvexMeasureNs1122.convex_measure_eq_lem_5946 h polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356]
    have e2 : ∀ t, ConvexMeasureNs1122 n n' t → tensorLiouvilleDef_126 (z ⊞₂ c • n) t = tensorLiouvilleDef_126 z t + c * tensorLiouvilleDef_126 n t := by
      intro t pt
      rw [convex_measure_eq_lem_500, key _ _ pt core_arithmetic_eq_zero_lem_70, convex_measure_eq_lem_500 t z, convex_measure_eq_lem_500 t n]
    rw [ConvexMeasureNs1122.core_arithmetic_eq_lem_10146 h polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356, key _ _ tensorPower h_eq_hyp_1184, key _ _ tensorPower polynomialRingsDef_452, key _ _ tensorPower polynomial_rings_eq_of_mvpoly_poly_lem_1356, e1, e2 x polynomialRingsDef_452, e2 y polynomial_rings_eq_of_mvpoly_poly_lem_1356,
      e2 n suppCoeffSumDef_2]
    push_cast
    ring

end PlacedTensorLiouville.CoreArithmeticNs3666
