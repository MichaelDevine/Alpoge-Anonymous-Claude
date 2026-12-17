import Proofs.MvPolynomial.MvpolyDetLinearMap2
import Proofs.WittVector.WittMvpolyRingHom3

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_lem_31277 : auxDef_8127 := by
  intro h_step_27836 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z
  refine aux_iff_lem_394.2 fun I hI => ?_
  have aux_sym_8921 : D p K I Q ∈ submoduleDef_45 p dep K 1 N := aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha).trans (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_9927 d n M) →
      D p K I Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => aux_iff_lem_549.2 fun a ha => by
    have h1 := aux_iff_lem_549.1 (aux_mem_lem_270 I (hω ω h)) a ha
    have h2 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a := aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (AuxNs4345.aux_sym_6817 p n K dep Ξ) (D p K I Q) ∈ submoduleDef_45 p (auxDef_2553 d n) K 1 (M * θ) :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (AuxNs4345.mem_of_mvpoly_lem_35 hn h_step_53136 aux_sym_8921) a ha).trans hN
  have h0 := h_step_27836 d n M p hp K θ _ hθ hsub fun ω h => AuxNs4345.mem_of_eval_lem hn ω (hind ω h)
  rw [← AuxNs4345.eval_lem_8 hn z, h0, map_zero]

end aux_sym_5167.aux_sym_9444
