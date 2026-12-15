import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart3
import Proofs.WittSubspace.WittSubspaceNs738WittEq70

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro h_step_hyp_31558 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I hI => ?_
  have IsPolyCoeffNatDegLePred6 : D p K I Q ∈ IsSubmoduleAbsLePred p dep K 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ abelianHeightsDef_770 d n M) →
      D p K I Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => supp_iff_lem_16.2 fun a ha => by
    have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
    have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a := sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (WittSubspaceNs738.IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) (D p K I Q) ∈ IsSubmoduleAbsLePred p (primeDef_54 d n) K 1 (M * θ) :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 (WittSubspaceNs738.witt_subspace_mem_of_tot_deg_lem_2 hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6) a ha).trans hN
  have h0 := h_step_hyp_31558 d n M p hp K θ _ hθ hsub fun ω h => WittSubspaceNs738.witt_subspace_mem_lem_210 hn ω (hind ω h)
  rw [← WittSubspaceNs738.witt_subspace_eq_lem_308 hn z, h0, map_zero]

end Arithmetic2.PolynomialRingsNs1992
