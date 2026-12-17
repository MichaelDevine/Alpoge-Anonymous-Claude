module
public import Proofs.IntermediateField.IntermediateFieldMvpolyIUnion
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly59

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

theorem aux_lem_11059 : auxDef_670 := by
  intro hD h_step_46992
  refine aux_lem_32379 _ ?_ h_step_46992
  intro k _ _ r ι ρ hρ ω G hS h_step_8071 hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ h_step_39047
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, h_step_51716⟩ := aux_lem_21288 k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS h_step_8071 hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := h_step_39047 q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, h_step_51716 γ hγ x o hx hxo, hxq, hx'⟩

end AuxNs3019.AuxNs3294
