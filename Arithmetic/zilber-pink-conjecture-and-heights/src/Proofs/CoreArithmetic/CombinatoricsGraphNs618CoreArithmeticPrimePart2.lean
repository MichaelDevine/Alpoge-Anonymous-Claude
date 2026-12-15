module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_prop_of_prime_lem_102 {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : ConvexMeasureNs210 K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : towerBound → Γ₁} {R : towerBound → Γ} {Z₀ : towerBound → Θ} (hT : Loc T) (hR : MatrixLinearNs1134 R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, ConvexMeasureConeNs2 Z₀ (z v)) (h_le_hyp_10418 : IsConvexMeasureEqPred184 T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W R)) s) ^ 2 =
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, h_discr_finrank_eq_hyp_2, h_mem_hyp_3366⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hR hi.symm
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top W) (B.mvpoly_poly_eq_lem_14 W) := by
    show B.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W = 0
    rw [convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B
  have hnN : ConvexMeasureConeNs14 (B.top W) ∧ B.ArtinGaloisNs2186 (B.top W) := ⟨(WittSubspaceNs122.coreArithmeticDef_824 (W := W) B).1, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).1⟩
  have h_step_hyp_56464 : ConvexMeasureConeNs14 (B.mvpoly_poly_eq_lem_14 W) ∧ B.ArtinGaloisNs2186 (B.mvpoly_poly_eq_lem_14 W) := ⟨(WittSubspaceNs122.coreArithmeticDef_824 (W := W) B).2, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).2⟩
  have hnR : B.top W = IsMvpolyPolyIdealEqZeroPred12 W R := h_discr_finrank_eq_hyp_2.top
  have hoff : ∀ y : W.M.F, ConvexMeasureConeNs2 Z₀ y →
      FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y ∧ tensorLiouvilleDef_126 (B.top W) y = 0 ∧ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 W) y = 0 :=
    fun y hy => convex_measure_eq_zero_lem_976 h_eq_hyp_3362 hnN h_step_hyp_56464 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy h_mem_hyp_3366)
  have h_step_hyp_2832 : ConvexMeasureConeNs2 Z₀ (t • IsMvpolyPolyIdealEqZeroPred12 W T) := (closed_abs_eq_lem_2 Z₀).1.smul t _ ((convex_measure_eq_lem_6708 (W := W) hT).mono h_le_hyp_10418)
  have h_mem_hyp_2564 : ∀ v ∈ insert w N, ConvexMeasureConeNs2 Z₀ (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T) v) := by
    intro v core_arithmetic_eq_lem_15176
    rcases eq_or_ne v w with rfl | h
    · simpa using h_step_hyp_2832
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 core_arithmetic_eq_lem_15176).resolve_left h)
  have hk : ∀ v ∈ insert w N, FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T) v) :=
    fun v core_arithmetic_eq_lem_15176 => (hoff _ (h_mem_hyp_2564 v core_arithmetic_eq_lem_15176)).1
  have h_witt_le_hyp := sum_mem_lem_820 (p := p) (N := insert w N) (z := Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) (s := s) h_eq_hyp_3362 hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v core_arithmetic_eq_lem_15176 => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ core_arithmetic_eq_lem_15176) hw))]
    simp
  have h_integral_hyp_50 : convexMeasureDef_844 p (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W R)) s =
      convexMeasureDef_844 p (insert w N) (fun v => Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply convex_measure_eq_zero_lem_892
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : tensorLiouvilleDef_126 (convexMeasureDef_844 p (insert w N) (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) s) (B.top W) = 0 := by
    have hK := convex_measure_prop_lem_498 (p := p) (N := insert w N) (z := Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) (s := s) h_eq_hyp_3362 hk
    have h1 := (h_eq_hyp_3362.polynomial_rings_iff_lem_330 _).1 hK
    have hpos := sum_le_lem_424 (p := p) (N := insert w N) (z := Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) (s := s) (B.top W)
    have h_lt_hyp_1972 := sum_le_lem_424 (p := p) (N := insert w N) (z := Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T)) (s := s) (B.mvpoly_poly_eq_lem_14 W)
    have e1 : ∑ v ∈ insert w N, tensorLiouvilleDef_126 (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [convex_measure_eq_lem_500]; exact (hoff _ (h_mem_hyp_2564 v core_arithmetic_eq_lem_15176)).2.1
    have e2 : ∑ v ∈ insert w N, tensorLiouvilleDef_126 (Function.update z w (t • IsMvpolyPolyIdealEqZeroPred12 W T) v) (B.mvpoly_poly_eq_lem_14 W) = 0 :=
      Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [convex_measure_eq_lem_500]; exact (hoff _ (h_mem_hyp_2564 v core_arithmetic_eq_lem_15176)).2.2
    linarith
  rw [h_integral_hyp_50, h_witt_le_hyp, hsum, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hip, mul_pow, hnR, convex_measure_eq_lem_5852 hR.1]
  ring

end AnalyticZeroFree
