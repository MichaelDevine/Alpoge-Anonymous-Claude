import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

theorem abs_eq_lem_1492 : PrimeZmodStruct8 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok h_eq_hyp_4572 D m h s σ k V y a IsConvexMeasureExistsPred82 hM hC h_lin_indep_not_hyp hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (InjSurjStruct dep T).Nonempty := ⟨⟨(i, 0), (h_lin_indep_not_hyp i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, zmodDef_340 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (h_lin_indep_not_hyp i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (h_lin_indep_not_hyp i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.absDef_576, (IsConvexMeasureExistsPred82 dep p W n ζ ξ κ l E hC d.deriv_norm_eventually_lem σ s).2.2.2 ω γ]
    exact G.ConvexMeasureFiniteNs.convex_measure_prop_lem_432 d ⟨⟨(i, 0), (h_lin_indep_not_hyp i).1⟩⟩ hA hN hΔ ω γ

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
