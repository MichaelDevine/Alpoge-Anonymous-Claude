module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasure834
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.CoreArithmetic.CoreArithmeticNs3972CoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_eq_of_zmod_lem_210 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → ConvexMeasureNs1988 w (ZMod q')) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (10 * r : ℝ≥0)⁻¹ (tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : σ × Fin (r + 1) => q')
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : σ × Fin (r + 1) => q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => F φ β.2))))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have h_step_hyp_42946 := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), ConvexMeasureConeNs14 ((F α.1 α.2).Y fun o => X o α) ∧
      ConvexMeasureConeNs2 (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod ((F α.1 α.2).mean _ (h_step_hyp_42946.1 α)), (F α.1 α.2).fix _ (h_step_hyp_42946.1 α)⟩
  obtain ⟨K, hK, h_le_hyp_10896, -⟩ := convex_measure_mem_lem_294 h_step_hyp_42946.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (core_arithmetic_prop_lem_1546 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (core_arithmetic_prop_lem_1546 Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • core_arithmetic_prop_lem_1546 Finset.univ fun φ : σ =>
        core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (CombinatoricsGraphVarNs.convex_measure_eq_lem_336 _ _ _).symm
  have hs := ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972.core_arithmetic_eq_lem_3968 hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => h_le_hyp_10896 (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (core_arithmetic_prop_lem_1546 Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hK e.toEmbedding (fun i _ => h_le_hyp_10896 _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072
