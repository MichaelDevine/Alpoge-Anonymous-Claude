module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureNonemptyPart2
import Proofs.MatrixLinear.ConvexMeasureNs952MatrixLinearMatrixPart2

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
  unfold submoduleDef_226
  rw [S.m.lift_inf Z Z' (S.convex_measure_le_lem_1184.trans h),
    (ConvexMeasureNs952.matrix_linear_prop_of_matrix_lem_110 S.coreArithmeticDef_44).u_inf, inf_inf_distrib_left]
theorem log_height_exp_card_exists_lem : (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) : ℝ) =
    (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := MatrixLinearNs1568 S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => ConvexMeasureNs952.convex_measure_iff_lem_96.symm)]

private theorem GeneralPosition.tensor_liouville_le_lem_6 {S : ConvexMeasureNs860 dep} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ}
    (h : S.GeneralPosition t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem convex_measure_le_lem_2854 {Z : S.Ω.Sub Unit} (h : S.X.CoreArithmeticNs16 S.P ≤ Z) :
    matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) ≤ matrixLinearDef_900 (S.m.lift Z) ∧
      matrixLinearDef_900 (S.m.lift Z) ≤ matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) + 2 * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have hK := inf_eq_right.2 (S.convex_measure_le_lem_1184.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.convex_measure_le_lem_1602] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)))
  refine ⟨hK ▸ S.m.prop_fld_1546 Z, (hK ▸ S.m.log_le_lem_776 Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [ConvexMeasureNs952.convex_measure_le_lem_1378 S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.card_abs_le_lem_104 hr hε]

private theorem card_abs_le_lem_38 : S.X.convexMeasureDef_642 S.P = matrixLinearDef_900 (S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) := by
  rw [CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, inf_eq_right.2 S.convex_measure_le_lem_1320]; rfl
end ConvexMeasureNs860

theorem matrix_linear_eq_lem_60 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤
      C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, count⟩ := ConvexMeasureNs952.ncard_le_lem_4 dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.log_height_exp_card_exists_lem, abs_of_nonneg ht.tensor_liouville_le_lem_6]
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  set b := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)
  set g := matrixLinearDef_900 (S.abelianHeightsDef_4 t)
  have hg : 0 ≤ g := convex_measure_eq_zero_lem_754 (M := S.m.N) (ι := Unit) ▸ tendsto_mono_exists_lem_2.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.card_abs_le_lem_52
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := ConvexMeasureNs952.convex_measure_le_lem_1378 S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.tensor_liouville_le_lem_6
  have e := mul_le_mul_of_nonneg_left (ConvexMeasureNs952.convex_measure_le_lem_3506 S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem convex_measure_le_lem_878 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    matrixLinearDef_900 (⊤ : S.m.N.Sub Unit) - matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C, hC, count⟩ := ConvexMeasureNs952.card_ncard_le_lem_10 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.tensor_liouville_le_lem_6]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  set b := (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ)
  have hk : matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t) := tendsto_mono_exists_lem_2.monotone inf_le_left
  have IsAbsExistsPred156 := ConvexMeasureNs952.card_ncard_le_lem_20 S t ht.high
  have top := (S.convex_measure_le_lem_2854 (le_top : S.X.CoreArithmeticNs16 S.P ≤ ⊤)).2
  have low := (S.convex_measure_le_lem_2854 le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.convex_measure_le_lem_1320] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.card_abs_le_lem_52
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.tensor_liouville_le_lem_6
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (ConvexMeasureNs952.convex_measure_le_lem_3506 S) hε.le
  nlinarith [S.card_abs_le_lem_38, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.prodDef_138 * (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) by linarith [ht.ker]) c₂]

theorem abs_le_lem_2124 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z,
    S.X.CoreArithmeticNs16 S.P ≤ Z → Z ≤ S.X.M S.P →
    |matrixLinearDef_900 (S.submoduleDef_226 t Z) - (matrixLinearDef_900 Z - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := matrix_linear_eq_lem_60 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_step_hyp_45248⟩ := convex_measure_le_lem_878 dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have convex_measure_eq_lem_6174 := ConvexMeasureNs952.matrix_linear_eq_of_matrix_lem_436 S.coreArithmeticDef_44 ((S.abelianHeightsDef_4 t).pow _) (S.m.lift Z)
  rw [card_eq_lem_550] at convex_measure_eq_lem_6174
  have mono : matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) : S.m.N.Sub Unit) ≤
      matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    tendsto_mono_exists_lem_2.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := tendsto_mono_exists_lem_2.monotone
    (le_top : (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.convex_measure_le_lem_2854 (le_top : S.X.CoreArithmeticNs16 S.P ≤ ⊤)
  have z := S.convex_measure_le_lem_2854 hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := h_step_hyp_45248 S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.convex_measure_lt_lem_122
  rw [abs_le, ConvexMeasureNs860.submoduleDef_226]; constructor <;> nlinarith [S.card_abs_le_lem_38, top.1, top.2, z.1, z.2]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
