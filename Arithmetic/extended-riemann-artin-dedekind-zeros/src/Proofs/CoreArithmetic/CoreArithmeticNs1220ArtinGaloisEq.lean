module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs1220

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem artin_galois_eq_lem_510 (g : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem
  conv_lhs => rw [← convex_measure_eq_zero_lem_972 (X := W.M.F) g]
  exact dist_smul g x 0

theorem core_arithmetic_eq_lem_8866 {A : towerBound → Γ} {A₀ : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A A₀)) :
    ∃ N : W.M.F, IsMvpolyPolyIdealEqZeroPred12 W A = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀) ⊞₂ N ∧ norm_integral_eq_of_measurable_lem N = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W A₀) := by
  obtain ⟨B, hB⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := WittSubspaceNs122.supp_abs_exists_lem hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : IsMvpolyPolyIdealEqZeroPred12 W A = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₁) := by
    rw [← h1.top, ← WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := W) (⟨g, I₁⟩ : WittSubspaceNs122)]
    unfold WittSubspaceNs122.top; rw [v1]
  have e2 : IsMvpolyPolyIdealEqZeroPred12 W A₀ = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₂) := by
    rw [← h2.top, ← WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := W) (⟨g, I₂⟩ : WittSubspaceNs122)]
    unfold WittSubspaceNs122.top; rw [v2]
  have e : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀) = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I₁ ∪ I₂)) := by
    rw [← hB.top, ← WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := W) (⟨g, I₁ ∪ I₂⟩ : WittSubspaceNs122)]
    unfold WittSubspaceNs122.top; rw [v]
  refine ⟨g • convexMeasureDef_424 W I₂, ?_, ?_⟩
  · rw [e1, e, ← convex_measure_eq_lem_3814, ← convex_measure_eq_zero_of_disjoint_lem hd]
  · rw [artin_galois_eq_lem_510, e2, artin_galois_eq_lem_510]
    have h1 := (convex_measure_eq_lem_1878 (W := W) I₂).2
    have h2 := convex_measure_eq_lem_5852 (W := W) (convex_measure_eq_lem_7544 I₂)
    exact (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (h1.trans h2.symm)

theorem core_arithmetic_le_lem_6766 {A : towerBound → Γ} {A₀ : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (absDef_484 A (G ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W A₀)) (IsMvpolyPolyIdealEqZeroPred12 W A) ^ 2 ≤
      norm_integral_eq_of_measurable_lem G ^ 2 + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W A) ^ 2 - 2 * (tensorLiouvilleDef_126 G (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) - tensorLiouvilleDef_126 G (IsMvpolyPolyIdealEqZeroPred12 W A₀)) + norm_integral_eq_of_measurable_lem G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := convex_measure_iff_lem_102.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, h_le_hyp_12796⟩ := core_arithmetic_eq_lem_8866 (W := W) hu
  obtain ⟨hP, hP0⟩ := convex_measure_eq_zero_lem_1022 (W := W) hi
  set F₀ := IsMvpolyPolyIdealEqZeroPred12 W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := closed_abs_eq_lem_2 (X := W.M.F) A
  have hcc := ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hc.1 hc.2
  have hpr : ∀ u, absDef_484 A u = proj {y : W.M.F | ConvexMeasureConeNs2 A y} u := fun u => rfl
  have hfix : ConvexMeasureConeNs2 A₀ (ρ • F₀) := fun g hg => by
    rw [convex_measure_eq_lem_360, convex_measure_eq_lem_6708 hl₀ g hg]
  have h0 : absDef_484 A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [convex_measure_eq_lem_2438, disjoint_abs_eq_lem_4 hi hfix]
    exact (convex_measure_iff_lem_368 _).1 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hl₀) ρ)
  have hy : norm_integral_eq_of_measurable_lem (absDef_484 A z) ≤ norm_integral_eq_of_measurable_lem G := by
    have h1 := (convex_measure_exists_lem_332 hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := convex_measure_eq_lem_7224 G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold norm_integral_eq_of_measurable_lem
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have h_step_hyp_56518 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) F₀ = norm_integral_eq_of_measurable_lem F₀ ^ 2 := by
    have h3 : tensorLiouvilleDef_126 F₀ (IsMvpolyPolyIdealEqZeroPred12 W A) = 0 := by rw [convex_measure_eq_lem_500]; exact hP0
    rw [hP, convex_measure_eq_lem_500, convex_measure_eq_lem_5090, show tensorLiouvilleDef_126 F₀ (F₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A) = (norm_integral_eq_of_measurable_lem F₀ ^ 2 + norm_integral_eq_of_measurable_lem (F₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W A) ^ 2) / 2 from rfl, convex_measure_le_lem_3988, h3, convex_measure_le_lem_3588]
    ring
  have h_step_hyp_8818 : tensorLiouvilleDef_126 G (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) + ρ * norm_integral_eq_of_measurable_lem F₀ ^ 2 ≤ tensorLiouvilleDef_126 z (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) := by
    have h := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) G (ρ • F₀)
    rw [convex_measure_eq_lem_5064, h_step_hyp_56518] at h
    rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 G]; exact h
  set g := norm_integral_eq_of_measurable_lem G with hg
  set s := norm_integral_eq_of_measurable_lem F₀ with hs
  set i := tensorLiouvilleDef_126 G F₀ with hi'
  have hg0 : 0 ≤ g := convex_measure_eq_zero_lem_728 _
  have hs0 : 0 ≤ s := convex_measure_eq_zero_lem_728 _
  have h_lt_hyp_894 : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := abs_le_lem_606 _ _
  have hz2 : norm_integral_eq_of_measurable_lem z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have polynomial_rings_eq_lem_2624 : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have h_step_hyp_14068 : 0 ≤ ρ * s ^ 2 + i + t := by
    have matrix_linear_eq_zero_lem_1390 : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos h_lt_hyp_894 h_lt_hyp_894]
  have hzs : norm_integral_eq_of_measurable_lem z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (norm_integral_eq_of_measurable_lem z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (norm_integral_eq_of_measurable_lem z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [polynomial_rings_eq_lem_2624]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [convex_measure_eq_zero_lem_728 z, sq_nonneg (norm_integral_eq_of_measurable_lem z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (convex_measure_eq_zero_lem_728 z) hs0]
  have h_le_hyp_13008 : -(ρ * s ^ 2 + i + t) ≤ tensorLiouvilleDef_126 z N := by
    have h := abs_le_lem_606 z N
    rw [h_le_hyp_12796] at h
    linarith [(abs_le.1 h).1]
  have h_mem_hyp_1534 : tensorLiouvilleDef_126 G (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) - i - t ≤ tensorLiouvilleDef_126 z (IsMvpolyPolyIdealEqZeroPred12 W A) := by
    have h := convex_measure_le_lem_3684 z (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (convex_measure_le_of_closed_lem hc.1 hc.2 z).2.2.2.2 (IsMvpolyPolyIdealEqZeroPred12 W A) (convex_measure_eq_lem_6708 hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : norm_integral_eq_of_measurable_lem (absDef_484 A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hy 2
  have h_ne_hyp_304 : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [h_ne_hyp_304]
  nlinarith [hpc, hy2, h_mem_hyp_1534]

end ArtinDedekindLSeries.Filter.CoreArithmeticNs1220
