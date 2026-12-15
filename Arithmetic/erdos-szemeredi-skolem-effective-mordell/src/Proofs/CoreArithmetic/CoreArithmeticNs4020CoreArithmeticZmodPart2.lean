import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1102

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem core_arithmetic_prop_of_zmod_lem_66 {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (v : Fin 3) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E E₂) (y (mvpolyPolyDef_42 E E₂ ((convexMeasureDef_106 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  convex_measure_eq_lem_178 ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1).mono (convex_measure_eq_lem_2946 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) _))
    (((hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))).polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hE).2.1).mono
      (CombinatoricsGraphNs104.inj_eq_lem_156 _ _))

theorem core_arithmetic_eq_of_zmod_lem_24 (hp : 7 ≤ p) (θ : ℝ≥0) {y : ConvexMeasureNs1340 W (j + 1)} {y' : ConvexMeasureNs1340 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂)) (g : convexMeasureDef_312) :
    g • zmodDef_208 θ y y' E E₂ = zmodDef_208 θ y y' (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g E₂) := by
  unfold zmodDef_208
  rw [convex_measure_eq_lem_4742 hp hE.1 (core_arithmetic_prop_of_zmod_lem_66 hy hy' hE) θ g]
  congr 1
  funext v
  rw [convex_measure_eq_lem_3814, hy g _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE _)).1, convex_measure_eq_lem_5410,
    (hy'.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))) g _ (convex_measure_iff_lem_102.1 hE).2.1]

end CoreArithmeticNs1102

open CoreArithmeticNs1102 in
theorem core_arithmetic_eq_lem_7574 : CoreArithmeticNs1102 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : towerBound => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  have u₁ := (convex_measure_iff_lem_102.1 hA).1
  obtain ⟨eqv, -⟩ := convex_measure_eq_lem_4758 u₁ (convex_measure_le_lem_1530 A₁ (zmodDef_208 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : convex_measure_eq_lem_1760 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : convex_measure_eq_lem_1760 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ _), convex_measure_eq_lem_4778, core_arithmetic_eq_of_zmod_lem_24 hp θ hy hy' hA, g₂]

end Arithmetic2.E.CoreArithmeticNs4020
