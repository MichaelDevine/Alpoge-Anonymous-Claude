module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonemptyPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_iff_lem_66 (p : ℕ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    WittSubspaceNs1048.matrixLinearDef_1512 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittSubspaceNs1048.matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem convex_measure_iff_lem_96 {p : ℕ} {N : ℝ} {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} :
    a ∈ matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      WittSubspaceNs1048.matrixLinearDef_1512 p 1 a < N := by
  simp only [matrix_linear_nonempty_lem_12, MatrixLinearNs2330, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, sum_iff_lem_66]
  exact and_iff_right fun β => by positivity

theorem convex_measure_le_lem_4266 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    MatrixLinearNs2330 (0 : B → ℝ) c N = primeDef_218 B N := by
  ext x
  simp [MatrixLinearNs2330, primeDef_218, hc]

variable (S : ConvexMeasureNs860 dep)

theorem convex_measure_le_lem_26 (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem convex_measure_le_lem_1378 : S.P.ε ≤ 1 := by
  nlinarith [S.ok.card_le_lem_534, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))]

theorem card_le_lem_342 : Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.card_le_lem_534, S.ok.ε_pos]

theorem convex_measure_le_lem_3506 : S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ 2 * S.X.convexMeasureDef_642 S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.card_abs_le_lem_52).1, mul_le_mul_of_nonneg_right (card_le_lem_342 S) h0]

theorem ncard_le_lem_4 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ConvexMeasureNs860 dep,
    S.prodDef_138 * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤
        (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.prodDef_138 * ((1 + C * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine ⟨C * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep), by positivity, fun S =>
    ⟨ncard_prod_le_lem (convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := card_ncard_prod_le_lem_2 (τ := 0) (convex_measure_le_lem_26 S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [convex_measure_le_lem_4266 (c := 0 + (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) / S.P.N ≤
      Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by
    rw [div_le_iff₀ S.convex_measure_le_lem_744, mul_assoc, ← S.ok.abelian_heights_eq_lem_1160]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.convex_measure_le_lem_1602])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.convex_measure_le_lem_744 (Nat.cast_nonneg _)
    ((div_le_one S.convex_measure_le_lem_744).mp (hx.trans ((card_le_lem_342 S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.convex_measure_le_lem_4058.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem card_ncard_le_lem_10 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ConvexMeasureNs860 dep, ∃ V' : ℝ,
    S.prodDef_138 * V' ≤ (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := convex_measure_exists_lem_170 (WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine ⟨8 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * S.P.N := by rw [S.ok.abelian_heights_eq_lem_1160]; ring
  generalize 4 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.convex_measure_le_lem_744
  have hu : 0 ≤ (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := card_le_lem_342 S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (primeDef_218 _ (S.P.N - s)), ncard_prod_le_lem (convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, convex_measure_le_lem_1516 le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)) ≤
      volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) :=
    convex_measure_le_lem_1516 le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
