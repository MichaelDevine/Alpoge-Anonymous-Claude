import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe
import Proofs.WittSubspace.HeightsMatrixLinearEq
import Proofs.ConvexMeasure.ExplicitBoundsExpAbsStruct12
import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasureStruct84

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

variable {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ]

structure MatrixLinearNs2816 (Z : σ → convexMeasureDef_228) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → SchemesCurvesNs400
  h_step_hyp_5528 : ∀ v, N v = 0 → translation v = 1
  artin_galois_prop_lem_2318 : ∀ v, IsConvexMeasureExistsPred96 (convexMeasureDef_894 (translation v) Z) (convexMeasureDef_582 Z α γ 1 (N v)) π'
  convexMeasureDef_222 : MatrixLinearNs110.WittSubspaceNs624 A k
  prop_fld_570 : ∀ v, convexMeasureDef_222.submoduleZmodDef_2 v = CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
  prop_fld_1264 : ∀ v, convexMeasureDef_222.z v = translation v • y
  witt_subspace_eq_lem_1032 : ∀ v, convexMeasureDef_222.R v = ρ
  convex_measure_eq_lem_4866 : convexMeasureDef_222.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace MatrixLinearNs2816

variable {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : MatrixLinearNs2816 Z α γ y ρ k N H π')

def IsAbsExistsPred8 (s : ℤ × ℤ) : A.M.F := F.convexMeasureDef_222.convex_measure_eq_lem_120 (primeDef s)

def MatrixLinearNs106 (_F : MatrixLinearNs2816 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def matrixLinearDef_434 (_F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) :
    ℝ :=
  k * d.D y + S.schemesCurvesDef_788 * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end MatrixLinearNs2816

omit [Fintype σ] in
private lemma matrix_linear_eq_lem_11038 (Z : σ → convexMeasureDef_228) (α γ : σ) : convexMeasureDef_582 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [convexMeasureDef_582]
  · simp [convexMeasureDef_582, Function.update_of_ne h]

def IsExpInjAbsNePred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    IsConvexMeasureLePred44 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.ConvexMeasureReductionNs2 y →
        ConvexMeasureNs2026.ConvexMeasureNs836 y ρ →
    Nonempty (MatrixLinearNs2816 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem exp_exists_lem_14 : IsExpInjAbsNePred2 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : SchemesCurvesNs400, (N v = 0 → g = 1) ∧
      IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (convexMeasureDef_582 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := convex_measure_eq_lem_3284 Z _ z π _ hC
        (convex_measure_eq_lem_6908 Z z π hC α γ hαγ (N v))
    have h_step_hyp_38658 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (convexMeasureDef_582 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_38658 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, matrix_linear_eq_lem_11038]
      change card_abs_prod_le_lem (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [card_abs_prod_le_lem] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : MatrixLinearNs110.WittSubspaceNs624 A k :=
    { g := fun v => matrixMatrixDef_262 ℚ (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))
      det := fun v => by simp [matrixMatrixDef_262, Matrix.det_fin_two]
      IsMatrixLePred24 := fun v w hvw e => hvw (hinj (by simpa [matrixMatrixDef_262] using e.symm))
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
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [CoreArithmeticNs1622.coreArithmeticDef_22] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def IsMatrixLinearEqPred1686 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.MatrixLinearNs106 s →
        F.convexMeasureDef_222.MatrixLinearNs2764 (primeDef s)

theorem matrix_linear_eq_lem_874 : IsMatrixLinearEqPred1686 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [primeDef] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.convexMeasureDef_222.g v = matrixMatrixDef_262 ℚ (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) := by
    rw [F.convexMeasureDef_222.cast v, F.prop_fld_570 v]
  change F.convexMeasureDef_222.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [CoreArithmeticNs1622.core_arithmetic_eq_lem_25704 F.convexMeasureDef_222.toData2 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end ExplicitBounds.CoreArithmeticNs2066
