module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.CombinatoricsGraphSwapNs CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_384 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : CombinatoricsGraphNs702 g I I') {u : w.A.M.F}
    (h : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I) Unit (u.step a)) :
    ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, h_step_hyp_6472, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [convexMeasureDef_94] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm CombinatoricsGraphNs16 := ⟨convexMeasureDef_94 τ, convexMeasureDef_94 τ, hinv, hinv⟩
  have hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n := fun _ => rfl
  have h_cont_hyp_126 : g.1 = combinatoricsGraphDef_408 σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (combinatorics_graph_eq_lem_916 hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := h_step_hyp_6472
  have h₁ : (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I' := by rw [h_cont_hyp_126, combinatorics_graph_eq_lem_5960 hσ I, hI]
  have h₂ : (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I' := by rw [h_cont_hyp_126, combinatorics_graph_eq_lem_2784 hσ I, hI]
  intro a
  rw [convex_measure_mem_lem_412]
  exact CoreArithmeticNs170.Hom.abs_sum_exists_of_deg_lem (φ := w.A.act.hom g) (fun U hU => CoreArithmeticNs170.ConvexMeasureNs104.gen (convex_measure_mem_lem_92 h₁ h₂ hU)) (h a)

end ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170
