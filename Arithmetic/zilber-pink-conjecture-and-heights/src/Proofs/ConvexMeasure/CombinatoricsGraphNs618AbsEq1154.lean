module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1050

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {I₀ : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312}

private theorem abs_eq_lem_1154 : ConvexMeasureNs650 {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) y} :=
  ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)).1 (closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I₀)).2

private theorem convex_measure_eq_zero_lem_814 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) (θ : ℝ≥0) :
    θ • (g • convexMeasureDef_424 W I₀) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) = 0 := by
  have h : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) ⊞₂ g • convexMeasureDef_424 W I₀ = 0 := convex_measure_eq_lem_2220 hg
  rw [← convex_measure_eq_lem_5054, convex_measure_eq_lem_5090, h, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

private theorem convex_measure_prop_lem_1344 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u) (θ : ℝ≥0) :
    ConvexMeasureNs1122 (θ • (g • convexMeasureDef_424 W I₀)) (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) u := by
  have h : tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + tensorLiouvilleDef_126 u (g • convexMeasureDef_424 W I₀) = 0 := convex_measure_prop_lem_394 hg hu
  show tensorLiouvilleDef_126 u (θ • (g • convexMeasureDef_424 W I₀)) + tensorLiouvilleDef_126 u (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) = 0
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
  calc (θ : ℝ) * tensorLiouvilleDef_126 u (g • convexMeasureDef_424 W I₀) + θ * tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
      = θ * (tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + tensorLiouvilleDef_126 u (g • convexMeasureDef_424 W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem ConvexMeasureNs1050.convex_measure_prop_lem_1040 {η r : ℝ} {u u' : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u) (h : dist u u' ≤ r) : ConvexMeasureNs1050 I₀ (η + r) u' := by
  unfold ConvexMeasureNs1050 at hu ⊢
  calc dist u' (absDef_484 (IsPrimeLePred116 I₀) u') ≤ dist u' (absDef_484 (IsPrimeLePred116 I₀) u) := convex_measure_le_lem_2912 abs_eq_lem_1154 u' (abelian_heights_mem_of_submodule_lem_2 abs_eq_lem_1154 u)
    _ ≤ dist u' u + dist u (absDef_484 (IsPrimeLePred116 I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem ConvexMeasureNs1050.convex_measure_le_lem_38 {η : ℝ} {u : W.M.F} (hu : ConvexMeasureNs1050 I₀ η u) (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) u) := abelian_heights_mem_of_submodule_lem_2 abs_eq_lem_1154 u
  have hgp : g • absDef_484 (IsPrimeLePred116 I₀) u = absDef_484 (IsPrimeLePred116 I₀) u := hp g hg
  unfold ConvexMeasureNs1050 at hu
  calc dist (g • u) u ≤ dist (g • u) (g • absDef_484 (IsPrimeLePred116 I₀) u) + dist (g • absDef_484 (IsPrimeLePred116 I₀) u) u := dist_triangle _ _ _
    _ = dist u (absDef_484 (IsPrimeLePred116 I₀) u) + dist (absDef_484 (IsPrimeLePred116 I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (absDef_484 (IsPrimeLePred116 I₀) u) u]; linarith

theorem convex_measure_eq_lem_3250 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u u' : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u)
    (hu' : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) (u' ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) = dist u u' := by
  exact ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_814 hg θ) (convex_measure_prop_lem_1344 hg hu θ) (convex_measure_prop_lem_1344 hg hu' θ)

theorem convex_measure_eq_lem_6504 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {u u' : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u)
    (hu' : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • convexMeasureDef_424 W I₀) = mid (u ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) (u' ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (polynomial_rings_eq_lem_2166 u u' (1 / 2)) := abs_eq_lem_1154.convex u hu u' hu' _ ht
  unfold CoreArithmeticNs176.mid
  apply convex_measure_eq_lem_4812 ht
  · rw [convex_measure_eq_lem_3250 hg hu hm, convex_measure_eq_lem_3250 hg hu hu', convex_measure_mem_lem_296 u u' ht]
  · rw [convex_measure_eq_lem_3250 hg hm hu', convex_measure_eq_lem_3250 hg hu hu', convex_measure_eq_lem_434 u u' ht]

theorem convex_measure_le_lem_812 (hg : convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) {η : ℝ} {z y : W.M.F} (hz : ConvexMeasureNs1050 I₀ η z)
    (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) y ≤ tensorLiouvilleDef_126 z y - θ * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) y + 2 * η * norm_integral_eq_of_measurable_lem y := by
  have h_step_hyp_21172 : ConvexMeasureConeNs2 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) z) := abelian_heights_mem_of_submodule_lem_2 abs_eq_lem_1154 z
  have h_eq_hyp_7932 : dist z (absDef_484 (IsPrimeLePred116 I₀) z) ≤ η := hz
  have h1 := convex_measure_le_lem_66 y (z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) (absDef_484 (IsPrimeLePred116 I₀) z ⊞₂ θ • (g • convexMeasureDef_424 W I₀))
  have h2 : dist (z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) (absDef_484 (IsPrimeLePred116 I₀) z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) ≤ η := by
    have := convex_measure_eq_lem_7224 z (θ • (g • convexMeasureDef_424 W I₀)) (absDef_484 (IsPrimeLePred116 I₀) z) (θ • (g • convexMeasureDef_424 W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := convex_measure_le_lem_3684 y (absDef_484 (IsPrimeLePred116 I₀) z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
  rw [ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_814 hg θ) (convex_measure_prop_lem_1344 hg h_step_hyp_21172 θ), convex_measure_eq_lem_5064] at h3
  have h4 := convex_measure_le_lem_66 y (absDef_484 (IsPrimeLePred116 I₀) z) z
  rw [dist_comm] at h4
  have hy0 := convex_measure_eq_zero_lem_728 y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h_eq_hyp_7932 hy0
  rw [convex_measure_eq_lem_500 (z ⊞₂ θ • (g • convexMeasureDef_424 W I₀)) y, convex_measure_eq_lem_500 z y, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) y]
  linarith

theorem convex_measure_exists_lem_346 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    ∃ (B : WittSubspaceNs122) (u : W.M.F), B.IsConvexMeasureLePred136 Z ∧ ConvexMeasureNs956 u ∧ g • convexMeasureDef_424 W I₀ = u ⊞₂ B.mvpoly_poly_eq_lem_14 W := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g⁻¹ Z) (IsPrimeLePred116 (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (WittSubspaceNs122.core_arithmetic_le_lem_6 (I₀ ∪ (I \ I₀))).Is (IsPrimeLePred116 (I₀ ∪ (I \ I₀))) := CombinatoricsGraphNs104.convex_measure_iff_lem_158.2 rfl
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 (I₀ ∪ (I \ I₀))).IsConvexMeasureLePred136 (convex_measure_eq_lem_1760 g⁻¹ Z) := by
    show (WittSubspaceNs122.core_arithmetic_le_lem_6 (I₀ ∪ (I \ I₀))).polynomialRingsDef_42 ≤ Setoid.ker (convex_measure_eq_lem_1760 g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := CombinatoricsGraphNs104.convex_measure_eq_lem_2792 hB g
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_930] at hB'
  obtain ⟨I', hI'⟩ := (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 (I \ I₀)).convex_measure_eq_lem_1760 g
  refine ⟨(WittSubspaceNs122.core_arithmetic_le_lem_6 (I₀ ∪ (I \ I₀))).move g, g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [convex_measure_eq_of_disjoint_lem_68 hd, convex_measure_eq_lem_3814]
    simp only [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6, mul_one]

end AnalyticZeroFree
