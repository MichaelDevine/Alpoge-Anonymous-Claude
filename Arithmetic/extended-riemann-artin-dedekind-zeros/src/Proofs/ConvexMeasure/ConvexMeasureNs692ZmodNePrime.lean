module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs692
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.Full

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zmod_ne_of_prime_lem_8 {sc : CoreArithmeticNs3364} {τ' e : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (hE : ∀ P, Eqv (yp P))
    (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) :
    sc.ω.ConvexMeasureNs2124 e fun P => ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      (∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.primeDef_126 P (y.Y X)) ((w.core P).convexMeasureDef_4 (yp P E)) ≤ e := by
  classical
  obtain ⟨MatrixLinearNs766, h_step_hyp_61424, -⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (h MatrixLinearNs766 h_step_hyp_61424) le_rfl fun P _ hP => ?_
  intro X hX E h_step_hyp_57612 hτ
  obtain ⟨g, rfl⟩ := MatrixLinearNs1134.conj h_step_hyp_61424 hX
  have h_step_hyp_4904 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g⁻¹ E) := h_step_hyp_57612.convex_measure_eq_lem_1760 g⁻¹
  have h_le_hyp_8702 : ∀ α, card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g⁻¹ E o α ≠ matrixLinearDef_666 _ (fun o' => ((MatrixLinearNs766 o' α).val : ℤ)) o) ≤ τ' := by
    intro α
    have hA : Loc fun o => E o α ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (fun o' => ((convex_measure_eq_lem_1760 g MatrixLinearNs766 o' α).val : ℤ)) o := by
      refine Loc.convex_measure_eq_lem_7476 (Loc.mvpoly_poly_eq_lem_28 h_step_hyp_57612.1 hX.1) fun o o' ho => ?_
      simp only [Prod.mk.injEq] at ho
      simp only [matrixLinearDef_666, ho.1, ho.2]
    have e : (fun o => convex_measure_eq_lem_1760 g⁻¹ E o α ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (fun o' => ((MatrixLinearNs766 o' α).val : ℤ)) o) =
        convex_measure_eq_lem_1760 g⁻¹ (fun o => E o α ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (fun o' => ((convex_measure_eq_lem_1760 g MatrixLinearNs766 o' α).val : ℤ)) o) := by
      conv_lhs => rw [← ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g MatrixLinearNs766]
      rfl
    rw [e, convex_measure_eq_lem_3330 _ hA]
    exact hτ α
  have key := hP (convex_measure_eq_lem_1760 g⁻¹ E) h_step_hyp_4904 h_le_hyp_8702
  have hy : y.Y (convex_measure_eq_lem_1760 g MatrixLinearNs766) = g • y.Y MatrixLinearNs766 := (y.eqv g MatrixLinearNs766 h_step_hyp_61424).symm
  have hyp : yp P E = g • yp P (convex_measure_eq_lem_1760 g⁻¹ E) := by
    rw [hE P g _ h_step_hyp_4904, ← ConvexMeasureNs182.witt_subspace_eq_lem_1874, mul_inv_cancel, ConvexMeasureNs182.combinatorics_graph_eq_lem_4530]
  rw [hy, hyp, Core.convex_measure_eq_lem_3386, convex_measure_eq_lem_3732, _root_.dist_smul]
  exact key

end ArtinDedekindLSeries.Full.ConvexMeasureNs692
