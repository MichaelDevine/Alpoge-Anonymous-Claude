module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonempty
import Proofs.MatrixLinear.ConvexMeasureNs952MatrixLinearMatrix

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
theorem convex_measure_eq_lem_7276 (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.CoreArithmeticNs16 S.P ≤ Z') :
    S.submoduleDef_226 t (Z ⊓ Z') = S.submoduleDef_226 t Z ⊓ S.submoduleDef_226 t Z' := by
  rw [submoduleDef_226, S.m.lift_inf Z Z' (S.convex_measure_le_lem_1184.trans h), (ConvexMeasureNs952.matrix_linear_prop_of_matrix_lem_110 S.coreArithmeticDef_44).u_inf, inf_inf_distrib_left]
  rfl
theorem log_height_exp_card_exists_lem : (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) : ℝ) =
    (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ConvexMeasureNs952.convex_measure_iff_lem_96.symm))

private theorem GeneralPosition.tensor_liouville_le_lem_6 {S : ConvexMeasureNs860 dep} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem convex_measure_le_lem_2854 {Z : S.Ω.Sub Unit} (h : S.X.CoreArithmeticNs16 S.P ≤ Z) :
    matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) ≤ matrixLinearDef_900 (S.m.lift Z) ∧
      matrixLinearDef_900 (S.m.lift Z) ≤ matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) + 2 * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have lower := S.m.prop_fld_1546 Z
  have upper := S.m.log_le_lem_776 Z
  rw [inf_eq_right.2 (S.convex_measure_le_lem_1184.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) ≤ S.P.ε * (2 * S.X.convexMeasureDef_642 S.P) :=
    mul_le_mul (by nlinarith [ConvexMeasureNs952.convex_measure_le_lem_1378 S]) S.card_abs_le_lem_104
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.convex_measure_le_lem_1602]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem card_abs_le_lem_38 : S.X.convexMeasureDef_642 S.P = matrixLinearDef_900 (S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) := by
  rw [CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, inf_eq_right.2 S.convex_measure_le_lem_1320]
  rfl
end ConvexMeasureNs860

theorem matrix_linear_eq_lem_60 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, count⟩ := ConvexMeasureNs952.ncard_le_lem_4 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.tensor_liouville_le_lem_6
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.card_abs_le_lem_52
  have h_step_hyp_58512 := ConvexMeasureNs952.convex_measure_le_lem_3506 S
  have hε := S.ok.ε_pos
  have hε₁ := ConvexMeasureNs952.convex_measure_le_lem_1378 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.log_height_exp_card_exists_lem]
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_step_hyp_4904 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (2 * S.X.convexMeasureDef_642 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_58512 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have coeff_exists_of_mvpoly_poly_lem_32 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem convex_measure_le_lem_878 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    matrixLinearDef_900 (⊤ : S.m.N.Sub Unit) - matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, count⟩ := ConvexMeasureNs952.card_ncard_le_lem_10 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.tensor_liouville_le_lem_6
  have image := ConvexMeasureNs952.card_ncard_le_lem_20 S t ht.high
  have top := (S.convex_measure_le_lem_2854 (le_top (a := S.X.CoreArithmeticNs16 S.P))).2
  have IsPrimeCoeffLtPred := (S.convex_measure_le_lem_2854 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.convex_measure_le_lem_1320] at IsPrimeCoeffLtPred
  have l₂ := (abs_le.1 S.card_abs_le_lem_52).2
  have h_step_hyp_58512 := ConvexMeasureNs952.convex_measure_le_lem_3506 S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have artin_galois_eq_lem_782 : 0 ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) := sub_nonneg.2 (tendsto_mono_exists_lem_2.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.prodDef_138 * (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low artin_galois_eq_lem_782
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (2 * S.X.convexMeasureDef_642 S.P)) := by gcongr
  linarith [S.card_abs_le_lem_38]

theorem abs_le_lem_2124 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z, S.X.CoreArithmeticNs16 S.P ≤ Z → Z ≤ S.X.M S.P →
    |matrixLinearDef_900 (S.submoduleDef_226 t Z) - (matrixLinearDef_900 Z - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := matrix_linear_eq_lem_60 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_step_hyp_45248⟩ := convex_measure_le_lem_878 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have abelian_heights_eq_lem_3072 := h_step_hyp_45248 S (hS.trans (min_le_right ..)) t ht
  have convex_measure_eq_lem_6174 := ConvexMeasureNs952.matrix_linear_eq_of_matrix_lem_436 S.coreArithmeticDef_44 ((S.abelianHeightsDef_4 t).pow _) (S.m.lift Z)
  have below := tendsto_mono_exists_lem_2.monotone (sup_le_sup_left (S.m.mono hO) (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44))
  have above := tendsto_mono_exists_lem_2.monotone (le_top (a := ((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift Z))
  obtain ⟨u₁, tensorLiouvilleDef_56⟩ := S.convex_measure_le_lem_2854 (le_top (a := S.X.CoreArithmeticNs16 S.P))
  obtain ⟨z₁, z₂⟩ := S.convex_measure_le_lem_2854 hO
  rw [S.m.lift_top, top_inf_eq] at u₁ tensorLiouvilleDef_56
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [card_eq_lem_550] at convex_measure_eq_lem_6174
  have pos : 0 ≤ C₂ * S.P.ε * S.X.convexMeasureDef_642 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.convex_measure_lt_lem_122.le
  rw [ConvexMeasureNs860.submoduleDef_226, abs_le]
  constructor <;> linarith [S.card_abs_le_lem_38]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
