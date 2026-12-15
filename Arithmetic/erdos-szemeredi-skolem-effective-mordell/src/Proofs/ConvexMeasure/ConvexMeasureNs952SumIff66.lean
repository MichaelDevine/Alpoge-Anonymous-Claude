module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonempty

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_iff_lem_66 (p : ℕ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) : WittSubspaceNs1048.matrixLinearDef_1512 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittSubspaceNs1048.matrixLinearDef_1512, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem convex_measure_iff_lem_96 {p : ℕ} {N : ℝ} {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} :
    a ∈ matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N := by
  rw [sum_iff_lem_66]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem convex_measure_le_lem_4266 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : MatrixLinearNs2330 (0 : B → ℝ) c N = primeDef_218 B N := by
  ext x
  simp [primeDef_218, MatrixLinearNs2330, hc]

variable (S : ConvexMeasureNs860 dep)

theorem convex_measure_le_lem_26 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem convex_measure_le_lem_1378 : S.P.ε ≤ 1 := by
  have h := S.ok.card_le_lem_534
  have hb : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_le_lem_342 : Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos]

theorem convex_measure_le_lem_3506 : S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  have h := (abs_le.1 S.card_abs_le_lem_52).1
  have h₀ : 0 ≤ S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_le_lem_342 S) h₀
  nlinarith

theorem ncard_le_lem_4 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ConvexMeasureNs860 dep,
    S.prodDef_138 * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤
        (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.prodDef_138 * ((1 + C * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  obtain ⟨C, hC, IsSumZmodLePred8⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  set b : ℝ := ((Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℕ) : ℝ)
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC polynomial_rings_eq_lem_496, fun S => ⟨ncard_prod_le_lem (convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.convex_measure_le_lem_744
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.abelian_heights_eq_lem_1160 ▸ S.convex_measure_le_lem_1602
  have h_le_hyp_5800 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_le_hyp_418 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_le_hyp_5800.trans (card_le_lem_342 S))
    linarith
  refine (card_ncard_prod_le_lem_2 (convex_measure_le_lem_26 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [convex_measure_le_lem_4266 (by positivity)]
  refine mul_le_mul_of_nonneg_left ((IsSumZmodLePred8 _ _ hN polynomial_rings_eq_lem_496 h_le_hyp_418).1.trans ?_) S.convex_measure_le_lem_4058.le
  rw [mul_assoc]
  gcongr

theorem card_ncard_le_lem_10 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ConvexMeasureNs860 dep, ∃ V' : ℝ,
    S.prodDef_138 * V' ≤ (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, IsSumZmodLePred8⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  set b : ℝ := ((Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℕ) : ℝ)
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.convex_measure_le_lem_744
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.abelian_heights_eq_lem_1160]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_le_lem_342 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)) ≤ volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) :=
    convex_measure_le_lem_1516 le_rfl (by linarith)
  refine ⟨volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)), ncard_prod_le_lem (convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (IsSumZmodLePred8 _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := by gcongr
  linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
