module

public import Proofs.CoreArithmetic.CoreArithmeticNs74LimitsCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open CoreArithmeticNs3666 MatrixLinearNs370 CoreArithmeticNs3634
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def coreArithmeticDef_2112 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem core_arithmetic_eq_lem_6528 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.coreArithmeticDef_824 E hE).smul c⟩

variable [W.IsDense] {x y : (towerBound → Γ) → W.M.F}
theorem convex_measure_prop_lem_846 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (c : ℝ≥0) (hx' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c x)) (hy' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c y))
    {E E' V V' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E E') (mvpoly_poly_eq_lem_28 V V'))) :
    absDef_484 (mvpoly_poly_eq_lem_28 E V) ((x E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => V ω + V' ω)) =
      exp_le_of_measurable_lem W c x E ⊞₂ exp_le_of_measurable_lem W c y V := by
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  have hF : ConvexMeasureStruct116 fun E : towerBound → Γ => c • IsMvpolyPolyIdealEqZeroPred12 W E := core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 c
  have fix : ∀ {z : (towerBound → Γ) → W.M.F} {A A' : towerBound → Γ}, Eqv z → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A A') →
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A A') (z A' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + A' ω) := fun hz hA =>
    ((core_arithmetic_eq_lem_12078 hz hF.eqv).comp (convex_measure_eq_lem_4216 (coreArithmeticDef_2112 Γ).toEquiv)).polynomial_rings_exists_lem hA
  have sum_ne_zero_of_abs_lem := convex_measure_le_lem_634 ind (convex_measure_eq_lem_7102 E E') (convex_measure_eq_lem_7102 V V') (fix hx.eqv u) (fix hy.eqv u')
    (core_arithmetic_eq_lem_20798 hx hF (u.matrix_linear_eq_lem_2346 id).swap) (convex_measure_eq_lem_2370 hx.eqv c u ▸ hx'.coreArithmeticDef_824 E u.computable_eq_lem_10)
  rw [← convex_measure_eq_lem_2370 hx.eqv c u, ← convex_measure_eq_lem_2370 hy.eqv c u', (convex_measure_iff_lem_368 _).1 (hy'.coreArithmeticDef_824 V u'.computable_eq_lem_10), convex_measure_iff_lem_362, mul_zero] at sum_ne_zero_of_abs_lem
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sum_ne_zero_of_abs_lem (sq_nonneg _)))

theorem core_arithmetic_prop_lem_446 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (c : ℝ≥0) (hx' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c x)) (hy' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c y))
    (h : Le x y) : Le (exp_le_of_measurable_lem W c x) (exp_le_of_measurable_lem W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := sum_eq_zero_of_submodule_card_lem (Γ × Γ) hE.1
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E fun ω => (B ω).1) (mvpoly_poly_eq_lem_28 V fun ω => (B ω).2)) :=
    core_arithmetic_prop_lem_3102 (convex_measure_iff_lem_102.2 ⟨hE, (hB :), ind.symm⟩ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E V) B))
  have IsSumEqZeroPred6 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (mvpoly_poly_eq_lem_28 V fun ω => (B ω).2)) :=
    all.matrix_linear_eq_lem_2346 id
  have hF : ConvexMeasureStruct116 fun E : towerBound → Γ => c • IsMvpolyPolyIdealEqZeroPred12 W E := core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 c
  rw [← convex_measure_prop_lem_846 hx hy c hx' hy' all, ← convex_measure_prop_lem_846 hx hy c hx' hy' IsSumEqZeroPred6, core_arithmetic_eq_lem_6370]
  have fixed := core_arithmetic_eq_lem_6892 (coreArithmeticDef_2112 Γ) (core_arithmetic_prop_lem_540 hx hF hy.eqv hF.eqv h (convex_measure_eq_lem_2336.smul c)) _ _ all
  exact congrArg (absDef_484 (mvpoly_poly_eq_lem_28 E V)) fixed

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
