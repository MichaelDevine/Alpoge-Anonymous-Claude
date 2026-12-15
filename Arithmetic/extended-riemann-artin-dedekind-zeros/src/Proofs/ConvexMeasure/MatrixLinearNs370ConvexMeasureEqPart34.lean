module

public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeNeZeroPart2
import Proofs.ConvexMeasure.MatrixLinearNs370TendstoEq138Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem convex_measure_eq_lem_5248 :
    (convexMeasureDef_230 p h j θ ϱ).z = convex_measure_eq_lem_3002 (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).convex_measure_eq_lem_126 θ) :=
  (convex_measure_prop_of_prime_lem_44 p h j θ ϱ).z
theorem convex_measure_eq_lem_3668 {x} (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    FilteredRingGrading.WittSubspacePointsNs4 (convexMeasureDef_230 p h j θ ϱ).z (convexMeasureDef_230 p h j θ ϱ).z' x :=
  (convex_measure_prop_of_prime_lem_44 p h j θ ϱ).polynomial_rings_prop_lem_2038 hx
theorem convex_measure_eq_lem_5530 : FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_230 p h j θ ϱ).z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_230 p h j θ ϱ).z' :=
  (convex_measure_prop_of_prime_lem_44 p h j θ ϱ).abs_le_lem_984
theorem convex_measure_prop_lem_816 {u u'} (hu : FilteredRingGrading.ConvexMeasureShiftNs u u') (h₁ : FilteredRingGrading.WittSubspacePointsNs4 u u' n)
    (h₂ : FilteredRingGrading.WittSubspacePointsNs4 u u' n') :
    FilteredRingGrading.WittSubspacePointsNs4 u u' (convexMeasureDef_230 p h j θ ϱ).z ∧ FilteredRingGrading.WittSubspacePointsNs4 u u' (convexMeasureDef_230 p h j θ ϱ).z' :=
  (convex_measure_prop_of_prime_lem_44 p h j θ ϱ).convex_measure_prop_lem_644 hu h₁ h₂
theorem convex_measure_eq_lem_806 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (h' : FilteredRingGrading.ConvexMeasureShiftNs (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ n) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ n')) :
    (convexMeasureDef_230 p h' j θ ϱ).z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_230 p h j θ ϱ).z ∧
      (convexMeasureDef_230 p h' j θ ϱ).z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_230 p h j θ ϱ).z' := by
  have hz : (convexMeasureDef_230 p h' j θ ϱ).z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_230 p h j θ ϱ).z := by
    rw [convex_measure_eq_lem_5248, convex_measure_eq_lem_5248]
    exact (convex_measure_eq_lem_1796 _ hφ _ _ _ _ _).symm
  refine ⟨hz, (convex_measure_prop_of_prime_lem_44 p h' j θ ϱ).convex_measure_exists_lem_134 ?_ ((convex_measure_prop_lem_716 φ hφ).2 (convex_measure_eq_lem_5530 h j θ ϱ).2)⟩
  exact hz ▸ (convex_measure_eq_lem_2072 φ hφ).2 (ConvexMeasureNs20.matrix_linear_eq_lem_3368 _)
theorem convex_measure_le_lem_1830 (hM : M.mass_2 = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (convexMeasureDef_230 p h j θ ϱ).z) n ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (convexMeasureDef_230 p h j θ ϱ).z') n' ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (convex_measure_prop_of_prime_lem_44 p h j θ ϱ).integral_le_lem hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem convex_measure_le_lem_2900 (h_step_hyp_30926 : M.mass_2 = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, ConvexMeasureNs2062.convexMeasureDef_34 (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.convex_measure_le_lem_8 A) + dist y (y.convex_measure_le_lem_8 A) + 2 * A * √η :=
  FilteredRingGrading.convex_measure_le_lem_416 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem convex_measure_exists_lem_278 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β)
    (ξ : CurveReduction p M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_step_hyp_9558 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (c : Fin J → ConvexMeasureNs2026.ConvexMeasureNs20 M),
      (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 (α ⊞₂ β) (α' ⊞₂ β') S → FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = convex_measure_eq_lem_3002 R (κ • (α ⊞₂ β))) ∧
      (∀ i, ConvexMeasureNs876 e (c i) fun m => convexMeasureDef_230 p H.prop_fld_1302 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨h_step_hyp_9558, J, matrix_eq_zero_lem_168, main⟩ := sum_exists_lem_186 (p := p) hM H hβ ξ hξ s hε
  exact ⟨h_step_hyp_9558, J, matrix_eq_zero_lem_168, fun ϱ h_lt_hyp_82 j => let ⟨e, c, κ, R, _, he, hc, sum_ne_zero_of_abs_lem⟩ := main ϱ h_lt_hyp_82 j
    ⟨e, c, he.convex_measure_eq_lem_4796, ⟨κ, R, by rw [he.z, FilteredRingGrading.convex_measure_eq_lem_2798]⟩, hc, sum_ne_zero_of_abs_lem⟩⟩
theorem convex_measure_exists_lem_220 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β)
    (ξ : CurveReduction p M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K)
    (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β'))) (z : N.F)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_hyp_9558 : ℕ, ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j θ' ϱ))) z - ε ≤
        tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j θ ϱ))) z := by
  obtain ⟨h_step_hyp_9558, main⟩ := convex_measure_exists_lem_388 (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨h_step_hyp_9558, fun ϱ h_lt_hyp_82 j => (main ϱ h_lt_hyp_82 j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end PlacedTensorLiouville.MatrixLinearNs370
