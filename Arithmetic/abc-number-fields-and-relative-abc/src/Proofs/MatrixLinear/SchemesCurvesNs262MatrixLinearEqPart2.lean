import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.SchemesCurvesNs262
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem matrix_linear_eq_lem_6434 : IsWittSubspaceEqPred1260 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [primeDef] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matrixMatrixDef_262 ℚ (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) := by rw [F.E.cast v, F.submoduleZmodDef_2 v]
  have hl := CoreArithmeticNs1622.core_arithmetic_eq_lem_25704 F.E.toData2 hg s.1 s.2
  change F.E.toData2.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem matrix_linear_eq_lem_12160 : IsCoreArithmeticEqPred1982 := fun _ _ _ => matrix_linear_eq_lem_6434

theorem matrix_linear_eq_lem_3310 {σ : Type} [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) : convexMeasureDef_476 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [convexMeasureDef_476]
  · simp [convexMeasureDef_476, Function.update_of_ne h]

theorem matrix_linear_eq_lem_9792 (hV : IsConvexMeasureEqPred252) : IsExpInjAbsNePred := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_34918,
      h_step_hyp_1214, h_step_hyp_10822⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g Z) (convexMeasureDef_476 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := h_step_hyp_1214 Z z π hC α γ hαγ (N v)
    have h_step_hyp_38658 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have matrix_linear_eq_lem_5150 := Real.exp_pos (z γ - z α)
    have h2 := h_step_hyp_34918 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_38658 matrix_linear_eq_lem_5150.le])
    obtain ⟨g, hg⟩ := h_step_hyp_10822 Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose matrixLinearDef_936 hg0 using key
  let g : Fin k → SchemesCurvesNs400 := fun v => if N v = 0 then 1 else matrixLinearDef_936 v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : MatrixLinearNs110.WittSubspaceNs624 A k :=
    { g := fun v => matrixMatrixDef_262 ℚ (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))
      det := fun v => by simp [matrixMatrixDef_262, Matrix.det_fin_two]
      IsMatrixLePred24 := fun v w hvw e => hvw (hinj (by
        simp [matrixMatrixDef_262] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => CoreArithmeticNs1618.convex_measure_le_lem_210 (A := A.toConvexMeasureNs210) hint (g v)
      submoduleZmodDef_2 := fun v => CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.matrix_linear_eq_lem_120 (g v)
      H := H
      bound := fun v => by
        unfold matrixMatrixDef_2
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [CoreArithmeticNs1622.coreArithmeticDef_22, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [card_abs_prod_le_lem]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, matrix_linear_eq_lem_3310]
    change card_abs_prod_le_lem (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [card_abs_prod_le_lem] using h0
  · have e : g v = matrixLinearDef_936 v := if_neg h
    rw [e]
    exact hg0 v

theorem matrix_linear_eq_lem_664 : IsCoreArithmeticEqPred548 := fun hV _ _ => matrix_linear_eq_lem_9792 hV

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.SchemesCurvesNs262
