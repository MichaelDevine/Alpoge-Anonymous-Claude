module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open _root_.PlacedTensorLiouville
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
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.coreArithmeticDef_824 E hE).smul c⟩

variable [W.IsDense] {x y : (towerBound → Γ) → W.M.F}
theorem convex_measure_prop_lem_846 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (c : ℝ≥0) (hx' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c x))
    (hy' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c y)) {E E' V V' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E E') (mvpoly_poly_eq_lem_28 V V'))) :
    absDef_484 (mvpoly_poly_eq_lem_28 E V) ((x E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => V ω + V' ω)) = exp_le_of_measurable_lem W c x E ⊞₂ exp_le_of_measurable_lem W c y V := by
  have part : ∀ {A A' : towerBound → Γ} {z : (towerBound → Γ) → W.M.F}, ConvexMeasureStruct116 z → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A A') →
      (fun u => ConvexMeasureConeNs14 u ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A A') u) (z A' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A' fun ω => A ω + A' ω) := u.comp (convex_measure_eq_lem_4216 (coreArithmeticDef_2112 Γ).toEquiv)
      ⟨core_arithmetic_eq_lem_20798 hz (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 c) t, ((core_arithmetic_eq_lem_12078 hz.eqv (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 c).eqv).polynomial_rings_exists_lem t).mono
        (convex_measure_exists_lem_434 (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := convex_measure_le_lem_634 h.mvpoly_poly_val_le_lem (convex_measure_eq_lem_7102 E E') (convex_measure_eq_lem_7102 V V') (part hx h.computable_eq_lem_10).2
    (part hy h.snd).2 (part hx h.computable_eq_lem_10).1 (convex_measure_eq_lem_2370 hx.eqv c h.computable_eq_lem_10 ▸ hx'.coreArithmeticDef_824 E h.computable_eq_lem_10.computable_eq_lem_10)
  rw [← convex_measure_eq_lem_2370 hx.eqv c h.computable_eq_lem_10, ← convex_measure_eq_lem_2370 hy.eqv c h.snd,
    (convex_measure_iff_lem_368 _).1 (hy'.coreArithmeticDef_824 V h.snd.computable_eq_lem_10)] at bound
  simpa using bound

theorem core_arithmetic_prop_lem_446 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (c : ℝ≥0) (hx' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c x))
    (hy' : ConvexMeasureStruct116 (exp_le_of_measurable_lem W c y)) (h : Le x y) : Le (exp_le_of_measurable_lem W c x) (exp_le_of_measurable_lem W c y) := fun E V h_le_hyp_11556 => by
  have F := core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := sum_eq_zero_of_submodule_card_lem (Γ × Γ) h_le_hyp_11556.1
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E fun ω => (B ω).1) (mvpoly_poly_eq_lem_28 V fun ω => (B ω).2)) :=
    core_arithmetic_prop_lem_3102 (convex_measure_iff_lem_102.2 ⟨h_le_hyp_11556, hB, ind.symm⟩ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E V) B))
  have IsSumEqZeroPred6 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (mvpoly_poly_eq_lem_28 V fun ω => (B ω).2)) := all.matrix_linear_eq_lem_2346 id
  have step := core_arithmetic_eq_lem_6892 (coreArithmeticDef_2112 Γ) (core_arithmetic_prop_lem_540 hx F hy.eqv F.eqv h (convex_measure_eq_lem_2336.smul c)) _ _ all
  simp only [IsCoreArithmeticEqPred2, Function.comp_def, coreArithmeticDef_2112, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← convex_measure_prop_lem_846 hx hy c hx' hy' all, ← convex_measure_prop_lem_846 hx hy c hx' hy' IsSumEqZeroPred6, core_arithmetic_eq_lem_6370]
  exact congrArg (absDef_484 (mvpoly_poly_eq_lem_28 E V)) step

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
