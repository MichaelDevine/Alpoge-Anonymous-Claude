module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.CoreArithmeticNs2428SumLe320
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_508 {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → ConvexMeasureNs1988 w Γ} {S Λ e : ℝ}
    (h : ∀ l, TensorLiouvilleNs16 (F l) S Λ e) : TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have h_poly_hyp_12 : ∀ l, MatrixLinearNs1134 fun o => X o l := fun l =>
    ((convex_measure_iff_lem_316 (E := fun l o => X o l)).mp hX).1 l
  have h_step_hyp_51428 : ∀ l, MatrixLinearNs1134 fun o => X' o l := fun l =>
    ((convex_measure_iff_lem_316 (E := fun l o => X' o l)).mp hX').1 l
  have h_step_hyp_30820 : ∀ l, card_abs_prod_le_lem (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * artinGaloisDef_72 τ S :=
    fun l => h l _ _ (h_poly_hyp_12 l) (h_step_hyp_51428 l) τ h_le_hyp_8702 hτ1 (h_step_hyp_30820 l)
  show dist (ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X) (ConvexMeasureNs1988.IsConvexMeasureEqPred134 F X') ≤ N * e + N * Λ * artinGaloisDef_72 τ S
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  refine (CoreArithmeticNs2428.sum_le_lem_320 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * artinGaloisDef_72 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * artinGaloisDef_72 τ S := by simp; ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584
