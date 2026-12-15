import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1570

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Q : ℕ} {Δ : Type}

theorem core_arithmetic_eq_of_zmod_lem_242 {Z : towerBound → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (IsConvexMeasureExistsPred82 : Loc Z) (ha : ConvexMeasureConeNs2 Z a)
    {V : towerBound → ℤ} (hV : Loc V) {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g Z = Z) :
    g • coreArithmeticDef_2774 Z x a l V = coreArithmeticDef_2774 Z x a l (convex_measure_eq_lem_1760 g V) := by
  have loc : Loc (mvpolyPolyDef_12 (x ∘ Z) V) := (IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hV).convex_measure_eq_lem_7476 fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [coreArithmeticDef_2774, coreArithmeticDef_2774, convex_measure_eq_lem_4778, convex_measure_eq_lem_3814, ha g hg, smul_comm, convex_measure_eq_lem_5350 g loc]
  have move : convex_measure_eq_lem_1760 g (mvpolyPolyDef_12 (x ∘ Z) V) = mvpolyPolyDef_12 (x ∘ convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g V) := rfl
  rw [move, hg]

end CoreArithmeticNs1570

open CoreArithmeticNs1570 in
theorem core_arithmetic_eq_lem_7166 : CoreArithmeticNs1570 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hs.loc
  have h_step_hyp_11494 : ConvexMeasureConeNs2 E₀ (coreArithmeticDef_2774 Z x a l (core_arithmetic_iff_lem_206 E₀)) :=
    (convex_measure_le_lem_1530 (core_arithmetic_iff_lem_206 E₀) _).mono fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h]
  obtain ⟨eqv, -⟩ := convex_measure_eq_lem_4758 h₀ h_step_hyp_11494
  refine ⟨IsConvexMeasureIffPred24 E₀ (coreArithmeticDef_2774 Z x a l (core_arithmetic_iff_lem_206 E₀)), eqv, fun E hE h_step_hyp_43428 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.mvpoly_poly_eq_lem_28 i₀.2.1) (h_step_hyp_43428.1.mvpoly_poly_eq_lem_28 h_step_hyp_43428.2.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 i₀ h_step_hyp_43428 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h₀ hE) fun _ => rfl)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have artinGaloisDef_372 : convex_measure_eq_lem_1760 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← mvpolyPolyDef_420, convex_measure_exists_lem_258 h_step_hyp_11494, core_arithmetic_eq_of_zmod_lem_242 l hs.loc hs.fix (i₀.1.convex_measure_eq_lem_7476 fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h]) artinGaloisDef_372]
  rfl

end Arithmetic2.E.CoreArithmeticNs4020
