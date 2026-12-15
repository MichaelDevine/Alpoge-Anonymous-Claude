module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

theorem core_arithmetic_lt_lem_212 : IsWittSubspaceEqPred1166 := by
  intro hInv core_arithmetic_eq_lem_21646 h_step_hyp_42678 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittDef_72 p K n (β := β) den).coeff j ∈
      IsSubmoduleAbsLePred p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (core_arithmetic_eq_lem_21646 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have IsConvexMeasureExistsPred82 := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittDef_72 p K n (β := β) den) hD j hj).2
  exact h_step_hyp_42678 p K n (α ⊕ β) β (rel p K n den num) l (-wittTeichmullerCoeffDef_6 n (wittDef_72 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) IsConvexMeasureExistsPred82 j hj

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
