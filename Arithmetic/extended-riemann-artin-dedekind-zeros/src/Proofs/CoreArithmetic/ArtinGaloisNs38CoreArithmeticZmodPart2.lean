module

public import Proofs.CoreArithmetic.ArtinGaloisNs38IdealExists
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem core_arithmetic_prop_of_zmod_lem_80 (S : WittSubspaceNs1120 D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ) {B : WittSubspaceNs122} {G : towerBound → Γ} (hG : B.Is G) {G' : towerBound → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (IsMvpolyPolyIdealEqZeroPred12 W G) (IsMvpolyPolyIdealEqZeroPred12 W G') ≤ η₁) {F : towerBound → σ → ZMod (p ^ n)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, ConvexMeasureConeNs2 G' y₁ ∧ dist y y₁ ≤ η₃) (h_mem_hyp_1420 : ∃ y₀ : W.M.F, B.ArtinGaloisNs2186 y₀ ∧ dist y y₀ ≤ η₂)
    (h_step_hyp_48964 : ∃ z₀ : W.M.F, B.MatrixLinearNs2764 W z₀ ∧ dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (ideal_exists_lem W B ϱ (y ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, h_step_hyp_29442⟩ := hy
  obtain ⟨y₀, hy₀, h_step_hyp_60948⟩ := h_mem_hyp_1420
  obtain ⟨z₀, hz₀, h_step_hyp_35238⟩ := h_step_hyp_48964
  have h_step_hyp_32032 := zmod_eq_lem_682 S hA h_lt_hyp_82 hU hy₁ u φ
  generalize AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at h_step_hyp_32032 ⊢
  generalize AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F = m at h_step_hyp_32032 h_step_hyp_35238 ⊢
  have ho := (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) B).smul ϱ
  have h_step_hyp_41612 : ideal_exists_lem W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.convex_measure_eq_lem_4070 (ho.convex_measure_eq_lem_6714 ((WittSubspaceNs122.matrix_linear_eq_lem_3368 B).convex_measure_eq_lem_2440 (WittSubspaceNs122.convex_measure_eq_lem_4804 hy₀) ϱ)
      ((WittSubspaceNs122.matrix_linear_eq_lem_3368 B).convex_measure_eq_lem_2440 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 hz₀) ϱ))
  have h_step_hyp_15028 : ∀ a b : W.M.F, dist (ideal_exists_lem W B ϱ a) (ideal_exists_lem W B ϱ b) ≤ dist a b := fun a b => by
    unfold ideal_exists_lem
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = IsMvpolyPolyIdealEqZeroPred12 W G := hG.top
  have hswap : dist (ϱ • IsMvpolyPolyIdealEqZeroPred12 W G) (ϱ • IsMvpolyPolyIdealEqZeroPred12 W G') ≤ ϱ * η₁ := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (ideal_exists_lem W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W G') ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ≤ η₃ + ϱ * η₁ := by
    rw [← h_step_hyp_32032]
    unfold ideal_exists_lem
    rw [htop]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ hswap)
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_hyp_29442
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W G') ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) (ideal_exists_lem W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold ideal_exists_lem
    rw [htop]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h_step_hyp_29442
  have d3 : dist (ideal_exists_lem W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (by linarith)
    calc dist (ideal_exists_lem W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (ideal_exists_lem W B ϱ (y ⊞₂ m)) (ideal_exists_lem W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [h_step_hyp_41612]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((h_step_hyp_15028 _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (ideal_exists_lem W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W G') ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W)
    (ideal_exists_lem W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38
