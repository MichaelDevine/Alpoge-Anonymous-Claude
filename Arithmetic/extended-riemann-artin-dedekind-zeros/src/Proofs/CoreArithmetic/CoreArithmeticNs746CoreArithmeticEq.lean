module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs746

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_eq_lem_1460 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, ConvexMeasureNs1988 w (Γ i)) (X : towerBound → ∀ i, Γ i) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X := by
  classical
  show ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  have h_step_hyp_42946 := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have hN : ∀ α, ConvexMeasureConeNs14 ((F α).Y fun o => X o α) ∧ ConvexMeasureConeNs2 (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨convex_measure_mem_lem_406 w.A.prod ((F α).mean _ (h_step_hyp_42946.1 α)), (F α).fix _ (h_step_hyp_42946.1 α)⟩
  obtain ⟨K, hK, h_le_hyp_10896, -⟩ := convex_measure_mem_lem_294 h_step_hyp_42946.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hK e.symm.toEmbedding (fun i _ => h_le_hyp_10896 _)]
  rfl

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs746
