module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem core_arithmetic_eq_lem_1460 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, ConvexMeasureNs1988 w (Γ α))
    (Z : towerBound → ∀ α, Γ α) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y Z = (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun α o => Z o α)).mp IsConvexMeasureExistsPred82
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨convex_measure_mem_lem_406 w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => Z o α) =
    core_arithmetic_prop_lem_1546 Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := convex_measure_mem_lem_464 hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
