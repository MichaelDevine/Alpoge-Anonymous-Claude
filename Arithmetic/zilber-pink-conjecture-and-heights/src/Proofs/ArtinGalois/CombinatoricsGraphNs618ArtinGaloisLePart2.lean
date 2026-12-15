module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLeZmodPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

namespace ArtinGaloisNs2496

theorem artin_galois_le_lem_2900 (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => tensorLiouvilleDef_126 z (u i)).sum ≤ tensorLiouvilleDef_126 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [convex_measure_le_lem_3684 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem sum_le_lem_1084 (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) ≤ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) := by
  have h := artin_galois_le_lem_2900 w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem artin_galois_eq_lem_7324 {n n' : w.W.M.F} (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) :
    tensorLiouvilleDef_126 n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => tensorLiouvilleDef_126 n (u i)).sum ∧
      FilteredRingGrading.WittSubspacePointsNs4 n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (h_eq_hyp_3362.polynomial_rings_iff_lem_330 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [h_eq_hyp_3362.convex_measure_eq_lem_5946 ha ih'.2, ih'.1], h_eq_hyp_3362.convex_measure_eq_lem_6714 ha ih'.2⟩

theorem sum_mem_lem_1902 {n n' : w.W.M.F} (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) : tensorLiouvilleDef_126 n (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 n (u i) := by
  have h := (artin_galois_eq_lem_7324 w h_eq_hyp_3362 u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem artin_galois_eq_zero_lem_666 (n : ℕ) : IsPrimeSumIntegralNeZeroPred n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [IsPrimeSumIntegralNeZeroPred]

theorem combinatorics_graph_le_lem_22 (sc : CoreArithmeticNs3364) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.polynomial_rings_lt_lem_40
  have hT := sc.artin_galois_le_lem_1846
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end ArtinGaloisNs2496

open Classical in
theorem abs_prop_of_card_lem_2 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (w.artinGaloisDef_1486 injSumDef_2 J γ X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - CombinatoricsGraphNs232.sumDef_86 sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hX (ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1)
  have hB' : Setoid.ker X = B.polynomialRingsDef_42 := hB
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 w.W X = B.top w.W := by
    unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top; rw [hB']
  have h_eq_hyp_3362 := PolynomialRingsNs2332.artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have combinatorics_graph_ne_zero_lem_98 : w.artinGaloisDef_1486 injSumDef_2 J γ X = core_arithmetic_prop_lem_1546 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ injSumDef_2
    · rw [hy]; simp only [dif_pos h]
      exact PolynomialRingsNs2332.artin_galois_eq_lem_4182 w.toConvexMeasureReductionNs B (ConvexMeasureConeNs2.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.IsConvexMeasureLePred136 X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (h_eq_hyp_3362.polynomial_rings_iff_lem_330 0).2 (by simp)
  have h_abs_hyp_36 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |tensorLiouvilleDef_126 (B.top w.W) (y τ') - IsPrimeSumIntegralNeZeroPred sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ injSumDef_2
    · rw [hy]; simp only [dif_pos h]
      rw [convex_measure_eq_lem_500, ← h_step_hyp_45158]
      exact CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem_4 w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, convex_measure_eq_zero_lem_128, ha0 _ h, ArtinGaloisNs2496.artin_galois_eq_zero_lem_666, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.polynomial_rings_lt_lem_40.le) (by linarith [sc.artin_galois_le_lem_1846])
  rw [combinatorics_graph_ne_zero_lem_98, h_step_hyp_45158, convex_measure_eq_lem_500, ArtinGaloisNs2496.sum_mem_lem_1902 w h_eq_hyp_3362 _ _ hk, CombinatoricsGraphNs232.sumDef_86, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_abs_hyp_36).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (ArtinGaloisNs2496.combinatorics_graph_le_lem_22 sc _ hg).1.trans ho

open Classical in
theorem artin_galois_prop_of_card_lem_64 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122) (hB : norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -CombinatoricsGraphNs232.sumDef_86 sc a γ - o ≤ tensorLiouvilleDef_126 (w.artinGaloisDef_1486 injSumDef_2 J γ X) (B.mvpoly_poly_eq_lem_14 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have combinatorics_graph_ne_zero_lem_98 : w.artinGaloisDef_1486 injSumDef_2 J γ X = core_arithmetic_prop_lem_1546 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have h_abs_hyp_36 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -IsPrimeSumIntegralNeZeroPred sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ injSumDef_2
    · rw [hy]; simp only [dif_pos h]
      rw [convex_measure_eq_lem_500]
      exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_84 w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, convex_measure_eq_zero_lem_128, ha0 _ h, ArtinGaloisNs2496.artin_galois_eq_zero_lem_666]
      have := sc.polynomial_rings_lt_lem_40
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum h_abs_hyp_36).trans (ArtinGaloisNs2496.sum_le_lem_1084 w (B.mvpoly_poly_eq_lem_14 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (ArtinGaloisNs2496.combinatorics_graph_le_lem_22 sc _ hg).2
  rw [combinatorics_graph_ne_zero_lem_98, convex_measure_eq_lem_500]
  unfold CombinatoricsGraphNs232.sumDef_86
  linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
